module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Ring.Parity

/-! Chern–Weil algebra in a ring with a graded derivation.
`ε` is the grading automorphism (`±1` on even/odd elements) and `D` a square-zero derivation
twisted by `ε`. For an odd `ω`, the curvature `F = Dω + ω²` satisfies the Bianchi identity
`DF = Fω - ωF`, so graded traces of its powers are `D`-closed, and they are invariant under gauge
transformations by even invertible elements. -/
@[expose] public section
namespace CartanDetection
namespace GradedDifferential

variable {R : Type*} [Ring R]

/-- A square-zero derivation `D` twisted by an involutive ring automorphism `ε`. -/
structure IsGradedDerivation (ε : R →+* R) (D : R →+ R) : Prop where
  invol : ∀ a, ε (ε a) = a
  leibniz : ∀ a b, D (a * b) = D a * b + ε a * D b
  sq : ∀ a, D (D a) = 0
  anti : ∀ a, D (ε a) = -ε (D a)

/-- The curvature of the connection form `ω`. -/
def curv (D : R →+ R) (ω : R) : R := D ω + ω * ω

/-- The gauge transform `g⁻¹ ω g + g⁻¹ Dg`. -/
def gauge (D : R →+ R) (g gi ω : R) : R := gi * ω * g + gi * D g

section Basic
variable {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D)
include h

theorem D_one : D 1 = 0 := by
  have h1 := h.leibniz 1 1
  simp only [mul_one, map_one ε, one_mul] at h1
  exact left_eq_add.mp h1

theorem eps_D_of_even {a : R} (ha : ε a = a) : ε (D a) = -D a := by
  have h1 := h.anti a
  rw [ha] at h1
  exact (neg_eq_iff_eq_neg.mp h1.symm)

theorem eps_D_of_odd {a : R} (ha : ε a = -a) : ε (D a) = D a := by
  have h1 := h.anti a
  rw [ha, map_neg] at h1
  exact (neg_injective h1).symm

variable {ω : R} (hω : ε ω = -ω)
include hω

theorem eps_curv : ε (curv D ω) = curv D ω := by
  rw [curv, map_add, map_mul, eps_D_of_odd h hω, hω, neg_mul_neg]

/-- The Bianchi identity. -/
theorem D_curv : D (curv D ω) = curv D ω * ω - ω * curv D ω := by
  rw [curv, map_add, h.sq, h.leibniz, hω]
  noncomm_ring

theorem D_curv_pow (k : ℕ) : D (curv D ω ^ k) = curv D ω ^ k * ω - ω * curv D ω ^ k := by
  induction k with
  | zero => rw [pow_zero, D_one h, one_mul, mul_one, sub_self]
  | succ k ih =>
    rw [pow_succ, h.leibniz, ih, map_pow, eps_curv h hω, D_curv h hω]
    noncomm_ring

/-- Graded traces of powers of the curvature are closed. -/
theorem trace_D_curv_pow {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hT : ∀ a b, ε a = a → T (a * b) = T (b * a)) (k : ℕ) : T (D (curv D ω ^ k)) = 0 := by
  rw [D_curv_pow h hω, map_sub, hT _ _ (by rw [map_pow, eps_curv h hω]), sub_self]

omit hω
variable {g gi : R} (hg : ε g = g) (hgi : ε gi = gi) (h₁ : gi * g = 1) (h₂ : g * gi = 1)
include hg hgi h₁ h₂

theorem D_inv : D gi = -(gi * D g * gi) := by
  have h1 := h.leibniz gi g
  rw [h₁, D_one h, hgi] at h1
  have h2 : D gi * g = -(gi * D g) := eq_neg_of_add_eq_zero_left h1.symm
  calc D gi = D gi * g * gi := by rw [mul_assoc, h₂, mul_one]
    _ = -(gi * D g * gi) := by rw [h2, neg_mul]

include hω

theorem eps_gauge : ε (gauge D g gi ω) = -gauge D g gi ω := by
  rw [gauge, map_add, map_mul, map_mul, map_mul, hg, hgi, hω, eps_D_of_even h hg]
  noncomm_ring

/-- The curvature transforms by conjugation. -/
theorem curv_gauge : curv D (gauge D g gi ω) = gi * curv D ω * g := by
  have e1 (x : R) : g * (gi * x) = x := by rw [← mul_assoc, h₂, one_mul]
  rw [curv, gauge, map_add, h.leibniz, h.leibniz, h.leibniz, h.sq, hgi, map_mul, hgi, hω,
    D_inv h hg hgi h₁ h₂, curv]
  simp only [mul_add, add_mul, mul_assoc, neg_mul, mul_neg, e1, mul_zero, add_zero]
  abel

theorem curv_gauge_pow (k : ℕ) :
    curv D (gauge D g gi ω) ^ k = gi * curv D ω ^ k * g := by
  rw [curv_gauge h hω hg hgi h₁ h₂]
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, h₁]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc gi * curv D ω ^ k * g * (gi * curv D ω * g)
        = gi * curv D ω ^ k * (g * gi) * curv D ω * g := by noncomm_ring
      _ = gi * (curv D ω ^ k * curv D ω) * g := by rw [h₂]; noncomm_ring

/-- Graded traces of powers of the curvature are gauge invariant. -/
theorem trace_curv_gauge_pow {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hT : ∀ a b, ε a = a → T (a * b) = T (b * a)) (k : ℕ) :
    T (curv D (gauge D g gi ω) ^ k) = T (curv D ω ^ k) := by
  rw [curv_gauge_pow h hω hg hgi h₁ h₂, mul_assoc, hT _ _ hgi, mul_assoc, h₂, mul_one]

end Basic

/-! ### The straight path from `0` to a flat connection

For a central even `t` and an odd `Θ` with `DΘ = -Θ²` (the pullback of `γ⁻¹dγ`), the curvature of
`tΘ` is `Dt·Θ + (t² - t)Θ²`, and the trace of its `(k+1)`-st power is
`(k+1) · T(Dt · (t² - t)^k Θ^(2k+1))`. -/

theorem add_pow_of_sq_zero {A B : R} (hAA : A * A = 0) (hAB : A * B = B * A) (k : ℕ) :
    (A + B) ^ (k + 1) = B ^ (k + 1) + ((k + 1 : ℕ) : R) * (B ^ k * A) := by
  induction k with
  | zero => simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_one]; abel
  | succ k ih =>
    have e1 : B ^ k * A * A = 0 := by rw [mul_assoc, hAA, mul_zero]
    have e2 : B ^ k * A * B = B ^ (k + 1) * A := by rw [mul_assoc, hAB, ← mul_assoc, ← pow_succ]
    calc (A + B) ^ (k + 1 + 1) = (B ^ (k + 1) + ((k + 1 : ℕ) : R) * (B ^ k * A)) * (A + B) := by
          rw [pow_succ, ih]
      _ = B ^ (k + 1) * A + B ^ (k + 1) * B +
            (((k + 1 : ℕ) : R) * (B ^ k * A * A) + ((k + 1 : ℕ) : R) * (B ^ k * A * B)) := by
          noncomm_ring
      _ = B ^ (k + 1 + 1) + ((k + 1 + 1 : ℕ) : R) * (B ^ (k + 1) * A) := by
          rw [e1, e2, mul_zero, zero_add, ← pow_succ, Nat.cast_succ (k + 1)]
          noncomm_ring

section Path
variable {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D)
variable {t Θ : R} (ht : ∀ a, t * a = a * t) (hεt : ε t = t) (hΘ : ε Θ = -Θ)
  (hDΘ : D Θ = -(Θ * Θ)) (h2 : ∀ a : R, a + a = 0 → a = 0)
include h ht hεt

theorem delta_comm (a : R) : D t * a = ε a * D t := by
  have h1 := h.leibniz t a
  have h2' := h.leibniz a t
  rw [ht a, h2', hεt, ht (D a)] at h1
  exact (add_left_cancel (a := D a * t) (by rw [h1]; abel)).symm

include h2

theorem delta_sq : D t * D t = 0 := by
  have h1 := delta_comm h ht hεt (D t)
  rw [eps_D_of_even h hεt, neg_mul] at h1
  exact h2 _ (by nth_rewrite 1 [h1]; exact neg_add_cancel _)

include hΘ hDΘ

theorem curv_path : curv D (t * Θ) = D t * Θ + (t * t - t) * (Θ * Θ) := by
  rw [curv, h.leibniz, hεt, hDΘ, mul_assoc t Θ, ← mul_assoc Θ t, ← ht Θ]
  noncomm_ring

theorem path_pow (k : ℕ) :
    curv D (t * Θ) ^ (k + 1) = ((t * t - t) * (Θ * Θ)) ^ (k + 1) +
      ((k + 1 : ℕ) : R) * (((t * t - t) * (Θ * Θ)) ^ k * (D t * Θ)) := by
  have hu (a : R) : (t * t - t) * a = a * (t * t - t) := by
    rw [sub_mul, mul_sub, mul_assoc, ht a, ← mul_assoc, ht a, mul_assoc]
  have hδΘ : D t * Θ = -(Θ * D t) := by rw [delta_comm h ht hεt Θ, hΘ, neg_mul]
  have hδΘΘ : D t * (Θ * Θ) = Θ * Θ * D t := by
    rw [delta_comm h ht hεt (Θ * Θ), map_mul, hΘ, neg_mul_neg]
  have hAA : D t * Θ * (D t * Θ) = 0 := by
    calc D t * Θ * (D t * Θ) = D t * (Θ * D t) * Θ := by noncomm_ring
      _ = -(D t * D t * Θ * Θ) := by rw [← neg_eq_iff_eq_neg.mpr hδΘ]; noncomm_ring
      _ = 0 := by rw [delta_sq h ht hεt h2]; simp
  have hAB : D t * Θ * ((t * t - t) * (Θ * Θ)) = (t * t - t) * (Θ * Θ) * (D t * Θ) := by
    calc D t * Θ * ((t * t - t) * (Θ * Θ)) = (t * t - t) * (D t * (Θ * Θ) * Θ) := by
          rw [← mul_assoc, ← hu (D t * Θ)]; noncomm_ring
      _ = (t * t - t) * (Θ * Θ) * (D t * Θ) := by rw [hδΘΘ]; noncomm_ring
  rw [curv_path h ht hεt hΘ hDΘ h2]
  exact add_pow_of_sq_zero hAA hAB k

/-- The trace of a power of the curvature along the straight path. -/
theorem trace_path_pow {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hT : ∀ a b, ε a = -a → ε b = -b → T (a * b) = -T (b * a))
    (h2S : ∀ s : S, s + s = 0 → s = 0) (k : ℕ) :
    T (curv D (t * Θ) ^ (k + 1)) =
      (k + 1) • T (((t * t - t) * (Θ * Θ)) ^ k * (D t * Θ)) := by
  have hu (a : R) : (t * t - t) * a = a * (t * t - t) := by
    rw [sub_mul, mul_sub, mul_assoc, ht a, ← mul_assoc, ht a, mul_assoc]
  have hεu : ε (t * t - t) = t * t - t := by rw [map_sub, map_mul, hεt]
  have hεB : ε ((t * t - t) * (Θ * Θ)) = (t * t - t) * (Θ * Θ) := by
    rw [map_mul, hεu, map_mul, hΘ, neg_mul_neg]
  have hΘB : Commute Θ ((t * t - t) * (Θ * Θ)) := by
    change Θ * ((t * t - t) * (Θ * Θ)) = (t * t - t) * (Θ * Θ) * Θ
    rw [← mul_assoc, ← hu Θ]
    noncomm_ring
  rw [path_pow h ht hεt hΘ hDΘ h2 k, map_add, ← nsmul_eq_mul, map_nsmul]
  have hzero : T (((t * t - t) * (Θ * Θ)) ^ (k + 1)) = 0 := by
    have e : ((t * t - t) * (Θ * Θ)) ^ (k + 1) =
        ((t * t - t) * (Θ * Θ)) ^ k * (t * t - t) * Θ * Θ := by
      rw [pow_succ]; noncomm_ring
    have ha : ε (((t * t - t) * (Θ * Θ)) ^ k * (t * t - t) * Θ) =
        -(((t * t - t) * (Θ * Θ)) ^ k * (t * t - t) * Θ) := by
      rw [map_mul, map_mul, map_pow, hεB, hεu, hΘ, mul_neg]
    have h1 := hT _ _ ha hΘ
    have e' : Θ * (((t * t - t) * (Θ * Θ)) ^ k * (t * t - t) * Θ) =
        ((t * t - t) * (Θ * Θ)) ^ k * (t * t - t) * Θ * Θ := by
      rw [← mul_assoc, ← mul_assoc, (hΘB.pow_right k).eq, mul_assoc _ Θ, ← hu Θ]
      noncomm_ring
    rw [e', ← e] at h1
    exact h2S _ (by rw [eq_neg_iff_add_eq_zero] at h1; exact h1)
  rw [hzero, zero_add]

omit ht hεt h2 in
theorem D_sq_flat : D (Θ * Θ) = 0 := by
  rw [h.leibniz, hDΘ, hΘ]
  noncomm_ring

omit ht hεt h2 in
theorem D_pow_odd_flat (k : ℕ) : D (Θ ^ (2 * k + 1)) = -Θ ^ (2 * k + 2) := by
  have hε : ε ((Θ * Θ) ^ k) = (Θ * Θ) ^ k := by rw [map_pow, map_mul, hΘ, neg_mul_neg]
  have hD : D ((Θ * Θ) ^ k) = 0 := by
    induction k with
    | zero => rw [pow_zero, D_one h]
    | succ k ih =>
      have hε' : ε ((Θ * Θ) ^ k) = (Θ * Θ) ^ k := by rw [map_pow, map_mul, hΘ, neg_mul_neg]
      rw [pow_succ, h.leibniz, ih hε', D_sq_flat h hΘ hDΘ, zero_mul, mul_zero, add_zero]
  have e1 : Θ ^ (2 * k + 1) = (Θ * Θ) ^ k * Θ := by rw [pow_succ, pow_mul, pow_two]
  have e2 : Θ ^ (2 * k + 2) = (Θ * Θ) ^ k * (Θ * Θ) := by rw [pow_add, pow_mul, pow_two]
  rw [e1, e2, h.leibniz, hD, hε, hDΘ, zero_mul, zero_add, mul_neg]

/-- The path term with the differential of `t` moved to the front. -/
theorem path_term (k : ℕ) : ((t * t - t) * (Θ * Θ)) ^ k * (D t * Θ) =
    D t * ((t * t - t) ^ k * Θ ^ (2 * k + 1)) := by
  have hu (a : R) : (t * t - t) * a = a * (t * t - t) := by
    rw [sub_mul, mul_sub, mul_assoc, ht a, ← mul_assoc, ht a, mul_assoc]
  have hδB : Commute (D t) ((t * t - t) * (Θ * Θ)) := by
    change D t * ((t * t - t) * (Θ * Θ)) = (t * t - t) * (Θ * Θ) * D t
    rw [← mul_assoc, ← hu (D t), mul_assoc, delta_comm h ht hεt (Θ * Θ), map_mul, hΘ,
      neg_mul_neg]
    noncomm_ring
  have hB : ((t * t - t) * (Θ * Θ)) ^ k = (t * t - t) ^ k * (Θ * Θ) ^ k :=
    (show Commute (t * t - t) (Θ * Θ) from hu _).mul_pow k
  rw [← mul_assoc, ← (hδB.pow_right k).eq, hB, pow_succ, pow_mul, pow_two]
  noncomm_ring

/-- The trace of a power of the curvature along the straight path is the trace of an exact
element, once `Dt · (t² - t)^k` has a primitive `G`. -/
theorem trace_path_pow_exact {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hT : ∀ a b, ε a = -a → ε b = -b → T (a * b) = -T (b * a))
    (h2S : ∀ s : S, s + s = 0 → s = 0) (k : ℕ) {G : R} (hεG : ε G = G)
    (hG : ∀ a, G * a = a * G) (hDG : D G = D t * (t * t - t) ^ k) :
    T (curv D (t * Θ) ^ (k + 1)) = (k + 1) • T (D (G * Θ ^ (2 * k + 1))) := by
  rw [trace_path_pow h ht hεt hΘ hDΘ h2 T hT h2S k, path_term h ht hεt hΘ hDΘ h2 k]
  congr 1
  have hεm : ε (Θ ^ (2 * k + 1)) = -Θ ^ (2 * k + 1) := by
    rw [map_pow, hΘ, Odd.neg_pow ⟨k, rfl⟩]
  have e : D (G * Θ ^ (2 * k + 1)) =
      D t * ((t * t - t) ^ k * Θ ^ (2 * k + 1)) - G * Θ ^ (2 * k + 1) * Θ := by
    rw [h.leibniz, hεG, hDG, D_pow_odd_flat h hΘ hDΘ k, pow_succ (Θ) (2 * k + 1)]
    noncomm_ring
  have hz : T (G * Θ ^ (2 * k + 1) * Θ) = 0 := by
    have ha : ε (G * Θ ^ (2 * k + 1)) = -(G * Θ ^ (2 * k + 1)) := by
      rw [map_mul, hεG, hεm, mul_neg]
    have h1 := hT _ _ ha hΘ
    have e' : Θ * (G * Θ ^ (2 * k + 1)) = G * Θ ^ (2 * k + 1) * Θ := by
      rw [← mul_assoc, ← hG Θ, mul_assoc, mul_assoc, ← pow_succ', ← pow_succ]
    rw [e'] at h1
    exact h2S _ (by rw [eq_neg_iff_add_eq_zero] at h1; exact h1)
  rw [e, map_sub, hz, sub_zero]

end Path

/-! ### Perturbing a connection by a parallel, square-zero term

For odd `ω`, `β` with `β² = 0`, `Dβ + ωβ + βω = 0` and `β` commuting with the curvature `F` of
`ω`, and a central even `t`: the curvature of `ω + tβ` is `F + Dt·β`, and the trace of its
`(k+1)`-st power is `T(F^(k+1)) + (k+1) T(Dt · β F^k)`. -/

section Perturbation
variable {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D)
variable {t ω β : R} (ht : ∀ a, t * a = a * t) (hεt : ε t = t) (hω : ε ω = -ω) (hβ : ε β = -β)
  (hββ : β * β = 0) (hpar : D β + ω * β + β * ω = 0) (hβF : β * curv D ω = curv D ω * β)
include h ht hεt hω hβ hββ hpar

theorem curv_perturb : curv D (ω + t * β) = curv D ω + D t * β := by
  have e1 : D (t * β) = D t * β + t * D β := by rw [h.leibniz, hεt]
  have e2 : (ω + t * β) * (ω + t * β) =
      ω * ω + t * (ω * β + β * ω) + t * t * (β * β) := by
    calc (ω + t * β) * (ω + t * β)
        = ω * ω + ω * t * β + t * β * ω + t * (β * t) * β := by noncomm_ring
      _ = ω * ω + t * ω * β + t * β * ω + t * (t * β) * β := by rw [← ht ω, ← ht β]
      _ = ω * ω + t * (ω * β + β * ω) + t * t * (β * β) := by noncomm_ring
  have e3 : D β = -(ω * β + β * ω) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hpar
  rw [curv, map_add, e1, e2, hββ, e3, curv]
  noncomm_ring

include hβF

theorem trace_perturb_pow {S : Type*} [AddCommGroup S] (T : R →+ S) (k : ℕ) :
    T (curv D (ω + t * β) ^ (k + 1)) =
      T (curv D ω ^ (k + 1)) + (k + 1) • T (D t * (β * curv D ω ^ k)) := by
  have hF := eps_curv h hω
  have hδβ : D t * β = -(β * D t) := by rw [delta_comm h ht hεt β, hβ, neg_mul]
  have hδF : D t * curv D ω = curv D ω * D t := by rw [delta_comm h ht hεt (curv D ω), hF]
  have hAA : D t * β * (D t * β) = 0 := by
    calc D t * β * (D t * β) = D t * (β * D t) * β := by noncomm_ring
      _ = -(D t * D t * (β * β)) := by rw [← neg_eq_iff_eq_neg.mpr hδβ]; noncomm_ring
      _ = 0 := by rw [hββ, mul_zero, neg_zero]
  have hAB : D t * β * curv D ω = curv D ω * (D t * β) := by
    rw [mul_assoc, hβF, ← mul_assoc, hδF, mul_assoc]
  have hcomm : Commute (D t * β) (curv D ω) := hAB
  have e : curv D ω ^ k * (D t * β) = D t * (β * curv D ω ^ k) := by
    rw [← (hcomm.pow_right k).eq, mul_assoc]
  rw [curv_perturb h ht hεt hω hβ hββ hpar, add_comm (curv D ω),
    add_pow_of_sq_zero hAA hAB k, map_add, ← nsmul_eq_mul, map_nsmul, e]

end Perturbation

/-! ### The connection of a projection

For an even idempotent `e`, the connection `ω = e·De - De·e` makes `e` parallel. For a central
even invertible `z`, the gauge transformation `g = 1 + (z - 1)e` changes `ω` by
`β = z⁻¹ Dz · e`, which is square-zero, parallel and commutes with the curvature. -/

section Projection
variable {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D)
variable {e z zi : R} (hεe : ε e = e) (hee : e * e = e) (hz : ∀ a, z * a = a * z)
  (hzi : ∀ a, zi * a = a * zi) (hεz : ε z = z) (hεzi : ε zi = zi) (hziz : zi * z = 1)
  (hzzi : z * zi = 1) (h2 : ∀ a : R, a + a = 0 → a = 0)

/-- The connection form of the projection `e`. -/
def projConn (D : R →+ R) (e : R) : R := e * D e - D e * e

/-- The gauge transformation `1 + (z - 1)e`. -/
def projGauge (z e : R) : R := 1 + (z - 1) * e

/-- The change `z⁻¹ Dz · e` of the connection under `projGauge`. -/
def projShift (D : R →+ R) (z zi e : R) : R := zi * D z * e

include h hεe hee

theorem D_idem : D e = D e * e + e * D e := by
  have h1 := h.leibniz e e
  rwa [hee, hεe] at h1

theorem idem_D_idem : e * D e * e = 0 := by
  have h1 : e * D e = e * D e * e + e * D e := by
    conv_lhs => rw [D_idem h hεe hee]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hee]
  exact add_eq_right.mp h1.symm

theorem eps_projConn : ε (projConn D e) = -projConn D e := by
  rw [projConn, map_sub, map_mul, map_mul, hεe, eps_D_of_even h hεe]
  noncomm_ring

/-- `e` is parallel for `projConn`. -/
theorem projConn_parallel : D e + projConn D e * e - e * projConn D e = 0 := by
  have h0 := idem_D_idem h hεe hee
  have a1 : projConn D e * e = -(D e * e) := by
    rw [projConn, sub_mul, h0, mul_assoc, hee, zero_sub]
  have a2 : e * projConn D e = e * D e := by
    rw [projConn, mul_sub, ← mul_assoc, hee, ← mul_assoc, h0, sub_zero]
  rw [a1, a2]
  nth_rewrite 1 [D_idem h hεe hee]
  abel

theorem D_idem_eq : D e = e * projConn D e - projConn D e * e :=
  eq_sub_of_add_eq (sub_eq_zero.mp (projConn_parallel h hεe hee))

/-- The curvature commutes with `e`. -/
theorem curv_projConn_comm : curv D (projConn D e) * e = e * curv D (projConn D e) := by
  have hω := eps_projConn h hεe hee
  have hDe := D_idem_eq h hεe hee
  have hN := projConn_parallel h hεe hee
  generalize projConn D e = w at hω hDe hN ⊢
  have hDN : D w * e - w * D e - D e * w - e * D w = 0 := by
    have := congrArg D hN
    rw [map_zero, map_sub, map_add, h.sq, zero_add, h.leibniz, h.leibniz, hω, hεe] at this
    rw [← this]
    noncomm_ring
  have hgoal : curv D w * e - e * curv D w =
      (D w * e - w * D e - D e * w - e * D w) + (w * D e + D e * w + w * w * e - e * w * w) := by
    rw [curv]
    noncomm_ring
  rw [hDN, zero_add, hDe] at hgoal
  refine sub_eq_zero.mp (hgoal.trans ?_)
  noncomm_ring

include hz hzi hεz hεzi hziz hzzi

theorem projGauge_inv : projGauge zi e * projGauge z e = 1 := by
  have c : e * (z - 1) = (z - 1) * e := by rw [mul_sub, sub_mul, ← hz e, mul_one, one_mul]
  calc projGauge zi e * projGauge z e
      = 1 + (z - 1) * e + (zi - 1) * e + (zi - 1) * (e * (z - 1)) * e := by
        rw [projGauge, projGauge]; noncomm_ring
    _ = 1 + (z - 1) * e + (zi - 1) * e + (zi - 1) * (z - 1) * (e * e) := by rw [c]; noncomm_ring
    _ = 1 + (zi * z - 1) * e := by rw [hee]; noncomm_ring
    _ = 1 := by rw [hziz, sub_self, zero_mul, add_zero]

theorem eps_projGauge : ε (projGauge z e) = projGauge z e := by
  rw [projGauge, map_add, map_one, map_mul, map_sub, map_one, hεz, hεe]

theorem eps_projShift : ε (projShift D z zi e) = -projShift D z zi e := by
  rw [projShift, map_mul, map_mul, hεzi, hεe, eps_D_of_even h hεz]
  noncomm_ring

/-- The gauge transform of `projConn` is `projConn + projShift`. -/
theorem gauge_projConn :
    gauge D (projGauge z e) (projGauge zi e) (projConn D e) =
      projConn D e + projShift D z zi e := by
  have hinv := projGauge_inv h hεe hee hz hzi hεz hεzi hziz hzzi
  have hN := projConn_parallel h hεe hee
  have hδe : D z * e = e * D z := by rw [delta_comm h hz hεz e, hεe]
  generalize projConn D e = w at hN ⊢
  have hDg : D (projGauge z e) = D z * e + (z - 1) * D e := by
    rw [projGauge, map_add, D_one h, zero_add, h.leibniz, map_sub, map_sub, D_one h, sub_zero,
      map_one, hεz]
  have hcomm : w * projGauge z e - projGauge z e * w = (z - 1) * (w * e - e * w) := by
    have c : w * (z - 1) = (z - 1) * w := by rw [mul_sub, sub_mul, ← hz w, mul_one, one_mul]
    calc w * projGauge z e - projGauge z e * w = w * (z - 1) * e - (z - 1) * e * w := by
          rw [projGauge]; noncomm_ring
      _ = (z - 1) * (w * e - e * w) := by rw [c]; noncomm_ring
  have hsum : D (projGauge z e) + (w * projGauge z e - projGauge z e * w) = D z * e := by
    rw [hDg, hcomm]
    calc D z * e + (z - 1) * D e + (z - 1) * (w * e - e * w)
        = D z * e + (z - 1) * (D e + w * e - e * w) := by noncomm_ring
      _ = D z * e := by rw [hN, mul_zero, add_zero]
  have hgi : projGauge zi e * (D z * e) = zi * D z * e := by
    calc projGauge zi e * (D z * e) = D z * e + (zi - 1) * (e * D z) * e := by
          rw [projGauge]; noncomm_ring
      _ = D z * e + (zi - 1) * D z * (e * e) := by rw [← hδe]; noncomm_ring
      _ = zi * D z * e := by rw [hee]; noncomm_ring
  calc gauge D (projGauge z e) (projGauge zi e) w
      = projGauge zi e * projGauge z e * w +
          projGauge zi e * (D (projGauge z e) + (w * projGauge z e - projGauge z e * w)) := by
        rw [gauge]; noncomm_ring
    _ = w + projShift D z zi e := by rw [hinv, one_mul, hsum, hgi, projShift]

include h2

theorem projShift_sq : projShift D z zi e * projShift D z zi e = 0 := by
  have hδe : D z * e = e * D z := by rw [delta_comm h hz hεz e, hεe]
  have hzδ : D z * zi = zi * D z := by rw [delta_comm h hz hεz zi, hεzi]
  calc projShift D z zi e * projShift D z zi e
      = zi * D z * (e * zi) * (D z * e) := by rw [projShift]; simp only [mul_assoc]
    _ = zi * (D z * zi) * (e * D z) * e := by rw [← hzi e]; simp only [mul_assoc]
    _ = zi * zi * (D z * D z) * (e * e) := by rw [hzδ, ← hδe]; simp only [mul_assoc]
    _ = 0 := by rw [delta_sq h hz hεz h2]; simp

theorem projShift_parallel :
    D (projShift D z zi e) + projConn D e * projShift D z zi e +
      projShift D z zi e * projConn D e = 0 := by
  have hω := eps_projConn h hεe hee
  have hDe := D_idem_eq h hεe hee
  have hzδ : D z * zi = zi * D z := by rw [delta_comm h hz hεz zi, hεzi]
  have hDzi : D zi = -(zi * D z * zi) := D_inv h hεz hεzi hziz hzzi
  have hδδ := delta_sq h hz hεz h2
  generalize projConn D e = w at hω hDe ⊢
  have hδw : D z * w = -(w * D z) := by rw [delta_comm h hz hεz w, hω, neg_mul]
  have hzw : w * zi = zi * w := (hzi w).symm
  have hDβ : D (projShift D z zi e) = -(zi * D z * D e) := by
    rw [projShift, mul_assoc, h.leibniz, hεzi, h.leibniz, h.sq, eps_D_of_even h hεz, hDzi]
    calc -(zi * D z * zi) * (D z * e) + zi * (0 * e + -D z * D e)
        = -(zi * (D z * zi) * D z * e) - zi * D z * D e := by noncomm_ring
      _ = -(zi * zi * (D z * D z) * e) - zi * D z * D e := by rw [hzδ]; noncomm_ring
      _ = -(zi * D z * D e) := by rw [hδδ]; simp
  rw [hDβ, projShift, hDe]
  calc -(zi * D z * (e * w - w * e)) + w * (zi * D z * e) + zi * D z * e * w
      = -(zi * D z * (e * w - w * e)) + (w * zi) * D z * e + zi * D z * e * w := by noncomm_ring
    _ = -(zi * D z * (e * w - w * e)) + zi * (w * D z) * e + zi * D z * e * w := by
        rw [hzw]; noncomm_ring
    _ = 0 := by rw [← neg_eq_iff_eq_neg.mpr hδw]; noncomm_ring

theorem projShift_curv_comm :
    projShift D z zi e * curv D (projConn D e) = curv D (projConn D e) * projShift D z zi e := by
  have hF := curv_projConn_comm h hεe hee
  have hεF := eps_curv h (eps_projConn h hεe hee)
  generalize curv D (projConn D e) = F at hF hεF ⊢
  have hδF : D z * F = F * D z := by rw [delta_comm h hz hεz F, hεF]
  calc projShift D z zi e * F = zi * D z * (e * F) := by rw [projShift]; noncomm_ring
    _ = zi * (D z * F) * e := by rw [← hF]; simp only [mul_assoc]
    _ = (zi * F) * D z * e := by rw [hδF]; simp only [mul_assoc]
    _ = F * projShift D z zi e := by rw [hzi F, projShift]; noncomm_ring

end Projection

/-! ### Changing the frame

Let `Ω = r ω r⁻¹ + r D(r⁻¹)` be `ω` seen in another frame. A gauge transformation `c` in the old
frame is `r c r⁻¹` in the new one, and differences of connections and their covariant derivatives
are conjugated by `r`. -/

section Frame
variable {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D)
variable {r ri : R} (hr : ε r = r) (hri : ε ri = ri) (h₁ : ri * r = 1) (h₂ : r * ri = 1)
include h hr hri h₁ h₂

theorem D_inv_mul : D ri * r = -(ri * D r) := by
  have h1 := h.leibniz ri r
  rw [h₁, D_one h, hri] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- The gauge transform by `r c r⁻¹` of the connection in the new frame. -/
theorem gauge_frame (ω : R) {c ci : R} (hc : ε c = c) (hcic : ci * c = 1) :
    gauge D (r * c * ri) (r * ci * ri) (gauge D ri r ω) - gauge D ri r ω =
      r * (gauge D c ci ω - ω) * ri := by
  have hD := D_inv_mul h hr hri h₁ h₂
  have k1 (x : R) : ri * (r * x) = x := by rw [← mul_assoc, h₁, one_mul]
  have k2 (x : R) : ci * (c * x) = x := by rw [← mul_assoc, hcic, one_mul]
  have k3 (x : R) : D ri * (r * x) = -(ri * (D r * x)) := by
    rw [← mul_assoc, hD, neg_mul, mul_assoc]
  have e1 : D (r * c * ri) = D r * c * ri + r * D c * ri + r * c * D ri := by
    rw [h.leibniz, h.leibniz, map_mul, hr, hc]
    noncomm_ring
  rw [gauge, gauge, gauge, e1]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k1, k2, k3, mul_neg, neg_mul]
  abel

/-- Covariant derivatives of differences of connections are conjugated by the frame change. -/
theorem covariant_frame (ω : R) {β : R} (hβ : ε β = -β) :
    D (r * β * ri) + gauge D ri r ω * (r * β * ri) + r * β * ri * gauge D ri r ω =
      r * (D β + ω * β + β * ω) * ri := by
  have hD := D_inv_mul h hr hri h₁ h₂
  have k1 (x : R) : ri * (r * x) = x := by rw [← mul_assoc, h₁, one_mul]
  have k3 (x : R) : D ri * (r * x) = -(ri * (D r * x)) := by
    rw [← mul_assoc, hD, neg_mul, mul_assoc]
  have k4 (x : R) : r * (ri * x) = x := by rw [← mul_assoc, h₂, one_mul]
  have e1 : D (r * β * ri) = D r * β * ri + r * D β * ri - r * β * D ri := by
    rw [h.leibniz, h.leibniz, map_mul, hr, hβ]
    noncomm_ring
  rw [gauge, e1]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k1, k3, k4, mul_neg, neg_mul]
  abel

end Frame

end GradedDifferential
end CartanDetection
