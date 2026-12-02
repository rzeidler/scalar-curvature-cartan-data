module
public import CartanDetection.Lib.GradedDifferential
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! The Chern–Simons transgression formula, algebraically.

For odd `ω`, `β` in a ring with a graded derivation `D`, and a graded trace `T`, the difference
`T(curv(ω + β)^k) - T(curv(ω)^k)` is `T(D cs)`, where `cs = k ∫₀¹ β F_t^(k-1) dt` and `F_t` is the
curvature of `ω + tβ`. The integral is taken coefficientwise in the polynomial ring `R[X]`, to which
`ε`, `D` are extended coefficientwise; `cs` lies in any subring containing `β`, `curv ω`, the
covariant derivative of `β`, and closed under division by positive naturals. -/
@[expose] public section
namespace CartanDetection
namespace GradedDifferential

open Polynomial

variable {R : Type*} [Ring R]

/-! ### Two trace identities -/

/-- `T(D(β F^m)) = T((Dβ + ωβ + βω) F^m)` for odd `ω`, `β` and a trace `T` that is graded
symmetric on pairs of odd elements. -/
theorem trace_D_mul_curv_pow {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D) {ω β : R}
    (hω : ε ω = -ω) (hβ : ε β = -β) {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTo : ∀ a b, ε a = -a → ε b = -b → T (a * b) = -T (b * a)) (m : ℕ) :
    T (D (β * curv D ω ^ m)) = T ((D β + ω * β + β * ω) * curv D ω ^ m) := by
  have hG : ε (curv D ω ^ m) = curv D ω ^ m := by rw [map_pow, eps_curv h hω]
  have ho : ε (β * curv D ω ^ m) = -(β * curv D ω ^ m) := by rw [map_mul, hβ, hG, neg_mul]
  have h1 := hTo _ _ ho hω
  have e : D (β * curv D ω ^ m) = (D β + ω * β + β * ω) * curv D ω ^ m -
      (β * curv D ω ^ m * ω + ω * (β * curv D ω ^ m)) := by
    rw [h.leibniz, hβ, D_curv_pow h hω]
    noncomm_ring
  rw [e, map_sub, map_add, h1, neg_add_cancel, sub_zero]

/-- For an (untwisted) derivation `δ`, an even `G` and a trace `T` symmetric against even
elements: `T(δ(G^(n+1)) G^l) = (n+1) T(δG · G^(n+l))`. -/
theorem trace_leibniz_pow {ε : R →+* R} {δ : R → R}
    (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b) {G : R} (hG : ε G = G)
    {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTe : ∀ a b, ε a = a → T (a * b) = T (b * a)) (n l : ℕ) :
    T (δ (G ^ (n + 1)) * G ^ l) = (n + 1) • T (δ G * G ^ (n + l)) := by
  induction n generalizing l with
  | zero => rw [zero_add, pow_one, zero_add, one_nsmul]
  | succ n ih =>
    have e : δ (G ^ (n + 1 + 1)) * G ^ l =
        δ (G ^ (n + 1)) * G ^ (l + 1) + G ^ (n + 1) * (δ G * G ^ l) := by
      rw [pow_succ G (n + 1), hδ, pow_succ' G l]
      noncomm_ring
    have e1 : n + (l + 1) = n + 1 + l := by omega
    have e2 : l + (n + 1) = n + 1 + l := by omega
    rw [e, map_add, ih, hTe (G ^ (n + 1)) (δ G * G ^ l) (by rw [map_pow, hG]), succ_nsmul (T _) (n + 1), mul_assoc,
      ← pow_add, e1, e2]

/-- Multiplying by a central even element preserves symmetry against even elements. -/
theorem mulLeft_trace_even {ε : R →+* R} {u : R} (hu : ∀ a, u * a = a * u) (hεu : ε u = u)
    {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTe : ∀ a b, ε a = a → T (a * b) = T (b * a)) (a b : R) (ha : ε a = a) :
    (T.comp (AddMonoidHom.mulLeft u)) (a * b) = (T.comp (AddMonoidHom.mulLeft u)) (b * a) := by
  change T (u * (a * b)) = T (u * (b * a))
  rw [← mul_assoc, hTe (u * a) b (by rw [map_mul, hεu, ha]), ← mul_assoc, ← mul_assoc, hu b]

/-- Multiplying by a central even element preserves graded symmetry on odd elements. -/
theorem mulLeft_trace_odd {ε : R →+* R} {u : R} (hu : ∀ a, u * a = a * u) (hεu : ε u = u)
    {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTo : ∀ a b, ε a = -a → ε b = -b → T (a * b) = -T (b * a)) (a b : R) (ha : ε a = -a)
    (hb : ε b = -b) :
    (T.comp (AddMonoidHom.mulLeft u)) (a * b) = -(T.comp (AddMonoidHom.mulLeft u)) (b * a) := by
  change T (u * (a * b)) = -T (u * (b * a))
  rw [← mul_assoc, hTo (u * a) b (by rw [map_mul, hεu, ha, mul_neg]) hb, ← mul_assoc, ← mul_assoc,
    hu b]

/-! ### Coefficientwise extension to polynomials -/

/-- The coefficientwise extension of an additive map to polynomials. -/
noncomputable def polyD (D : R →+ R) : R[X] →+ R[X] where
  toFun p := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero p.coeff)
  map_zero' := by ext n; simp
  map_add' p q := by ext n; simp

@[simp] theorem coeff_polyD (D : R →+ R) (p : R[X]) (n : ℕ) :
    (polyD D p).coeff n = D (p.coeff n) := by
  simp [polyD]

theorem polyD_graded {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D) :
    IsGradedDerivation (mapRingHom ε) (polyD D) where
  invol a := by ext n; simp [h.invol]
  leibniz a b := by
    ext n
    simp only [coeff_polyD, coeff_mul, coeff_add, map_sum, h.leibniz, Finset.sum_add_distrib,
      coe_mapRingHom, coeff_map]
  sq a := by ext n; simp [h.sq]
  anti a := by ext n; simp [h.anti]

/-- The `j`-th coefficient of a trace symmetric against even elements is again one. -/
theorem coeff_trace_even {ε : R →+* R} {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTe : ∀ a b, ε a = a → T (a * b) = T (b * a)) (j : ℕ) (a b : R[X])
    (ha : mapRingHom ε a = a) :
    (T.comp (lcoeff R j).toAddMonoidHom) (a * b) = (T.comp (lcoeff R j).toAddMonoidHom) (b * a) := by
  have ha' : ∀ i, ε (a.coeff i) = a.coeff i := fun i => by
    have := congrArg (fun p => p.coeff i) ha
    simpa [coeff_map] using this
  change T ((a * b).coeff j) = T ((b * a).coeff j)
  rw [coeff_mul, coeff_mul, map_sum, map_sum]
  rw [← Finset.Nat.sum_antidiagonal_swap (n := j) (f := fun p => T (b.coeff p.1 * a.coeff p.2))]
  exact Finset.sum_congr rfl fun p _ => hTe _ _ (ha' _)

/-- The `j`-th coefficient of a trace graded symmetric on odd elements is again one. -/
theorem coeff_trace_odd {ε : R →+* R} {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTo : ∀ a b, ε a = -a → ε b = -b → T (a * b) = -T (b * a)) (j : ℕ) (a b : R[X])
    (ha : mapRingHom ε a = -a) (hb : mapRingHom ε b = -b) :
    (T.comp (lcoeff R j).toAddMonoidHom) (a * b) =
      -(T.comp (lcoeff R j).toAddMonoidHom) (b * a) := by
  have ha' : ∀ i, ε (a.coeff i) = -a.coeff i := fun i => by
    have := congrArg (fun p => p.coeff i) ha
    simpa [coeff_map] using this
  have hb' : ∀ i, ε (b.coeff i) = -b.coeff i := fun i => by
    have := congrArg (fun p => p.coeff i) hb
    simpa [coeff_map] using this
  change T ((a * b).coeff j) = -T ((b * a).coeff j)
  rw [coeff_mul, coeff_mul, map_sum, map_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.Nat.sum_antidiagonal_swap (n := j)
    (f := fun p => -T (b.coeff p.1 * a.coeff p.2))]
  exact Finset.sum_congr rfl fun p _ => hTo _ _ (ha' _) (hb' _)

/-- Polynomials with coefficients in a subring. -/
def coeffSubring (B : Subring R) : Subring R[X] where
  carrier := {p | ∀ n, p.coeff n ∈ B}
  mul_mem' {p q} hp hq n := by
    rw [coeff_mul]
    exact B.sum_mem fun x _ => B.mul_mem (hp _) (hq _)
  one_mem' n := by
    rw [coeff_one]
    split_ifs
    exacts [B.one_mem, B.zero_mem]
  add_mem' {p q} hp hq n := by
    rw [coeff_add]
    exact B.add_mem (hp n) (hq n)
  zero_mem' n := by
    rw [coeff_zero]
    exact B.zero_mem
  neg_mem' {p} hp n := by
    rw [coeff_neg]
    exact B.neg_mem (hp n)

theorem mem_coeffSubring {B : Subring R} {p : R[X]} :
    p ∈ coeffSubring B ↔ ∀ n, p.coeff n ∈ B := Iff.rfl

theorem C_mem_coeffSubring {B : Subring R} {a : R} (ha : a ∈ B) : C a ∈ coeffSubring B := by
  intro n
  rw [coeff_C]
  split_ifs
  exacts [ha, B.zero_mem]

theorem X_mem_coeffSubring (B : Subring R) : (X : R[X]) ∈ coeffSubring B := by
  intro n
  rw [coeff_X]
  split_ifs
  exacts [B.one_mem, B.zero_mem]

/-! ### The transgression formula -/

/-- **Chern–Simons transgression.** For odd `ω`, `β` and a graded trace `T`, the difference of
the traces of the `k`-th powers of the curvatures of `ω + β` and `ω` is the trace of an exact
element `D cs`, with `cs` in any subring `B` containing `β`, the curvature of `ω`, the covariant
derivative of `β`, and closed under division by positive naturals. -/
theorem exists_transgression {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D) {ω β : R}
    (hω : ε ω = -ω) (hβ : ε β = -β) {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTe : ∀ a b, ε a = a → T (a * b) = T (b * a))
    (hTo : ∀ a b, ε a = -a → ε b = -b → T (a * b) = -T (b * a))
    (B : Subring R) (hβB : β ∈ B) (hFB : curv D ω ∈ B) (hNB : D β + ω * β + β * ω ∈ B)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ b ∈ B, ∃ c ∈ B, (n : R) * c = b) (k : ℕ) :
    ∃ cs ∈ B, T (curv D (ω + β) ^ k) - T (curv D ω ^ k) = T (D cs) := by
  -- inverses of the positive naturals
  have hu : ∀ n : ℕ, ∃ u ∈ B, ((n + 1 : ℕ) : R) * u = 1 := fun n =>
    hdiv (n + 1) n.succ_pos 1 B.one_mem
  choose u huB hu1 using hu
  have hun (n : ℕ) : u n * ((n + 1 : ℕ) : R) = 1 :=
    (Nat.cast_commute (n + 1) (u n)).eq.symm.trans (hu1 n)
  have huc (n : ℕ) (a : R) : u n * a = a * u n := by
    calc u n * a = u n * (a * ((n + 1 : ℕ) : R) * u n) := by rw [mul_assoc a, hu1, mul_one]
      _ = u n * ((n + 1 : ℕ) : R) * a * u n := by
        rw [← (Nat.cast_commute (n + 1) a).eq]; simp only [mul_assoc]
      _ = a * u n := by rw [hun, one_mul]
  have hεu (n : ℕ) : ε (u n) = u n := by
    calc ε (u n) = u n * ((n + 1 : ℕ) : R) * ε (u n) := by rw [hun, one_mul]
      _ = u n * ε (((n + 1 : ℕ) : R) * u n) := by rw [map_mul, map_natCast, mul_assoc]
      _ = u n := by rw [hu1, map_one, mul_one]
  have hDn (n : ℕ) : D (n : R) = 0 := by rw [← nsmul_one, map_nsmul, D_one h, nsmul_zero]
  have hDu (n : ℕ) : D (u n) = 0 := by
    have h1 := h.leibniz ((n + 1 : ℕ) : R) (u n)
    rw [hu1, D_one h, hDn, zero_mul, zero_add, map_natCast] at h1
    calc D (u n) = u n * ((n + 1 : ℕ) : R) * D (u n) := by rw [hun, one_mul]
      _ = 0 := by rw [mul_assoc, ← h1, mul_zero]
  -- the path `ω + tβ` in `R[X]`
  have hgr := polyD_graded h
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : R[X], Ω = C ω + X * C β := ⟨_, rfl⟩
  have hΩ : mapRingHom ε Ω = -Ω := by
    rw [hΩdef]
    simp only [coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, hω, hβ,
      map_neg, mul_neg, neg_add]
  have hCβ : mapRingHom ε (C β) = -C β := by
    simp only [coe_mapRingHom, map_C, hβ, map_neg]
  have hDC (a : R) : polyD D (C a) = C (D a) := by
    ext n
    rw [coeff_polyD, coeff_C, coeff_C]
    split_ifs <;> simp
  have hDX (p : R[X]) : polyD D (X * p) = X * polyD D p := by
    ext n
    cases n <;> simp
  have hXc (p : R[X]) : p * X = X * p := (commute_X p).eq.symm
  have hG : curv (polyD D) Ω =
      C (curv D ω) + X * C (D β + ω * β + β * ω) + X * X * C (β * β) := by
    have e : (C ω + X * C β) * (C ω + X * C β) =
        C ω * C ω + X * (C ω * C β + C β * C ω) + X * X * (C β * C β) := by
      calc (C ω + X * C β) * (C ω + X * C β)
          = C ω * C ω + C ω * X * C β + X * C β * C ω + X * (C β * X) * C β := by noncomm_ring
        _ = C ω * C ω + X * (C ω * C β + C β * C ω) + X * X * (C β * C β) := by
          rw [hXc (C ω), hXc (C β)]; noncomm_ring
    rw [curv, hΩdef, map_add (polyD D), hDX, hDC, hDC, e, curv]
    simp only [map_add, map_mul]
    noncomm_ring
  have hGB : curv (polyD D) Ω ∈ coeffSubring B := by
    rw [hG]
    exact add_mem (add_mem (C_mem_coeffSubring hFB)
      (mul_mem (X_mem_coeffSubring B) (C_mem_coeffSubring hNB)))
      (mul_mem (mul_mem (X_mem_coeffSubring B) (X_mem_coeffSubring B))
        (C_mem_coeffSubring (B.mul_mem hβB hβB)))
  have hGε : mapRingHom ε (curv (polyD D) Ω) = curv (polyD D) Ω := eps_curv hgr hΩ
  have hder : derivative (curv (polyD D) Ω) = polyD D (C β) + Ω * C β + C β * Ω := by
    rw [curv, hΩdef, map_add (polyD D), hDX, hDC, hDC]
    simp only [map_add, derivative_mul, derivative_C, derivative_X, zero_add, one_mul,
      add_zero, mul_zero]
    abel
  -- evaluation at `1` and `0`
  have hev1 (n : ℕ) : eval₂ (RingHom.id R) 1 (curv (polyD D) Ω ^ n) = curv D (ω + β) ^ n := by
    obtain ⟨e1, he1⟩ : ∃ e : R[X] →+* R, ∀ p, e p = eval₂ (RingHom.id R) 1 p :=
      ⟨eval₂RingHom' (RingHom.id R) (1 : R) fun a => Commute.one_right _, fun _ => rfl⟩
    have hX : e1 X = 1 := by rw [he1, eval₂_X]
    have hC (a : R) : e1 (C a) = a := by rw [he1, eval₂_C, RingHom.id_apply]
    rw [← he1, map_pow, hG]
    simp only [map_add, map_mul, hX, hC]
    rw [curv, curv, map_add D]
    noncomm_ring
  have hev0 (n : ℕ) : (curv (polyD D) Ω ^ n).coeff 0 = curv D ω ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_coeff_zero, ih, hG, pow_succ]; simp
  rcases k with _ | m
  · exact ⟨0, B.zero_mem, by simp⟩
  have hq : C β * curv (polyD D) Ω ^ m ∈ coeffSubring B :=
    mul_mem (C_mem_coeffSubring hβB) (pow_mem hGB m)
  have key (j : ℕ) : T ((curv (polyD D) Ω ^ (m + 1)).coeff (j + 1)) =
      T (D ((m + 1) • (u j * (C β * curv (polyD D) Ω ^ m).coeff j))) := by
    have hTje := coeff_trace_even (T.comp (AddMonoidHom.mulLeft (u j)))
      (mulLeft_trace_even (huc j) (hεu j) T hTe) j
    have hTjo := coeff_trace_odd (T.comp (AddMonoidHom.mulLeft (u j)))
      (mulLeft_trace_odd (huc j) (hεu j) T hTo) j
    have h2 := trace_leibniz_pow (ε := mapRingHom ε) (δ := fun p : R[X] => derivative p)
      (fun a b => derivative_mul) hGε _ hTje m 0
    have h1 := trace_D_mul_curv_pow hgr hΩ hCβ _ hTjo m
    rw [add_zero, pow_zero, mul_one, hder, ← h1] at h2
    change T (u j * (derivative (curv (polyD D) Ω ^ (m + 1))).coeff j) =
      (m + 1) • T (u j * (polyD D (C β * curv (polyD D) Ω ^ m)).coeff j) at h2
    rw [coeff_derivative, ← Nat.cast_succ, huc j, mul_assoc, hu1, mul_one, coeff_polyD] at h2
    rw [h2, map_nsmul, map_nsmul, h.leibniz, hDu, zero_mul, zero_add, hεu]
  refine ⟨∑ j ∈ Finset.range (curv (polyD D) Ω ^ (m + 1)).natDegree,
    (m + 1) • (u j * (C β * curv (polyD D) Ω ^ m).coeff j), ?_, ?_⟩
  · exact B.sum_mem fun j _ => B.nsmul_mem (B.mul_mem (huB j) (hq j)) _
  · rw [← hev1, ← hev0, eval₂_eq_sum_range]
    simp only [RingHom.id_apply, one_pow, mul_one]
    rw [Finset.sum_range_succ', map_add, add_sub_cancel_right, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => key j

/-- The transgression formula for all powers at once. -/
theorem exists_transgression_all {ε : R →+* R} {D : R →+ R} (h : IsGradedDerivation ε D)
    {ω β : R} (hω : ε ω = -ω) (hβ : ε β = -β) {S : Type*} [AddCommGroup S] (T : R →+ S)
    (hTe : ∀ a b, ε a = a → T (a * b) = T (b * a))
    (hTo : ∀ a b, ε a = -a → ε b = -b → T (a * b) = -T (b * a))
    (B : Subring R) (hβB : β ∈ B) (hFB : curv D ω ∈ B) (hNB : D β + ω * β + β * ω ∈ B)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ b ∈ B, ∃ c ∈ B, (n : R) * c = b) :
    ∀ k : ℕ, ∃ cs ∈ B, T (curv D (ω + β) ^ k) - T (curv D ω ^ k) = T (D cs) :=
  exists_transgression h hω hβ T hTe hTo B hβB hFB hNB hdiv

end GradedDifferential
end CartanDetection
