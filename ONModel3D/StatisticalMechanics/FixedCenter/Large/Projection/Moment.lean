module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Condition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic

/-! The square of the conditional drift is at least the conditioned
remainder of the square identity, center-kernel/projection.md, (7). The
omitted term is the quadratic form of the positive semidefinite matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Plane (magnet split)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B ψ : Poly I N}

/-- Integration against the exponential weight. -/
def mass (S : Poly I N) : C(I → Spin N, ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ σ, F σ * Real.exp (ev S σ) ∂prior I N
  map_add' F G := by
    simp only [ContinuousMap.add_apply, add_mul]
    exact integral_add (integrable_weight S F.continuous) (integrable_weight S G.continuous)
  map_smul' c F := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
      RingHom.id_apply]

omit [DecidableEq I] in
theorem mass_apply (S : Poly I N) (F : C(I → Spin N, ℝ)) :
    mass S F = ∫ σ, F σ * Real.exp (ev S σ) ∂prior I N := rfl

omit [DecidableEq I] in
theorem mass_add (S : Poly I N) (F G : C(I → Spin N, ℝ)) : mass S (F + G) = mass S F + mass S G :=
  map_add _ _ _

omit [DecidableEq I] in
theorem mass_sub (S : Poly I N) (F G : C(I → Spin N, ℝ)) : mass S (F - G) = mass S F - mass S G :=
  map_sub _ _ _

omit [DecidableEq I] in
theorem mass_sum {ι : Type*} (S : Poly I N) (s : Finset ι) (F : ι → C(I → Spin N, ℝ)) :
    mass S (∑ k ∈ s, F k) = ∑ k ∈ s, mass S (F k) := map_sum _ _ _

omit [DecidableEq I] in
theorem mass_mono (S : Poly I N) {F G : C(I → Spin N, ℝ)} (h : ∀ σ, F σ ≤ G σ) :
    mass S F ≤ mass S G :=
  integral_mono (integrable_weight S F.continuous) (integrable_weight S G.continuous)
    fun σ => mul_le_mul_of_nonneg_right (h σ) (Real.exp_pos _).le

omit [DecidableEq I] in
theorem mass_ev (S p : Poly I N) : mass S (evC p) = total S p := rfl

omit [DecidableEq I] in
theorem mass_condition (hab : a ≠ b) (S : Poly I N) {V : Poly I N} (hV : V ∈ visible I a b)
    (p : Poly I N) : mass S (condition hab S (evC p) * evC V) = total S (p * V) := by
  have h := integral_condition hab S (G := evC V) (visible_ev hab hV) (evC p)
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun σ => by
      dsimp only
      rw [ContinuousMap.mul_apply, mul_comm (condition hab S (evC p) σ)])
  · exact integral_congr_ae (ae_of_all _ fun σ => by
      dsimp only
      rw [ev_mul, evC_apply, evC_apply, mul_comm (ev V σ)])

/-- The conditioned remainder. -/
def rest (hab : a ≠ b) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (B ψ : Poly I N) :
    C(I → Spin N, ℝ) :=
  let S := act a u v J h B
  let M (i : I) := condition hab S (evC (X (i, a)))
  let P (i j : I) := condition hab S (evC (pairing a b i j))
  ∑ i, ∑ k ∈ outside a b, M i * evC (C (h i) * pderiv (i, k) ψ ^ 2) +
    ∑ i, ∑ j, P i j * evC (∑ k ∈ outside a b, ∑ l ∈ outside a b,
      pderiv (i, k) (pderiv (j, l) ψ) ^ 2) +
    ∑ e, P (u e) (v e) * evC (C (J e) * ∑ k ∈ outside a b,
      (pderiv (u e, k) ψ - pderiv (v e, k) ψ) ^ 2) -
    ∑ i, ∑ j, P i j * evC (∑ k ∈ outside a b, ∑ l ∈ outside a b,
      pderiv (i, k) ψ * pderiv (j, l) ψ * pderiv (i, k) (pderiv (j, l) B))

omit [DecidableEq I] in
theorem mass_rest (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b) :
    mass (act a u v J h B) (rest hab u v J h B ψ) =
      total (act a u v J h B) (remainder a b u v J h B ψ) := by
  let S := act a u v J h B
  have hw (i : I) (k : Fin N) : pderiv (i, k) ψ ∈ visible I a b := visible_pderiv hψ _
  have hc (c : ℝ) : (C c : Poly I N) ∈ visible I a b := (visible I a b).algebraMap_mem c
  have h1 (i : I) (k : Fin N) := mass_condition hab S
    (mul_mem (hc (h i)) (pow_mem (hw i k) 2)) (X (i, a))
  have h2 (i j : I) := mass_condition hab S (sum_mem fun k (_ : k ∈ outside a b) =>
    sum_mem fun l (_ : l ∈ outside a b) => pow_mem (visible_pderiv (hw j l) (i, k)) 2)
      (pairing a b i j)
  have h3 (e : E) := mass_condition hab S (mul_mem (hc (J e)) (sum_mem fun k
    (_ : k ∈ outside a b) => pow_mem (sub_mem (hw (u e) k) (hw (v e) k)) 2))
      (pairing a b (u e) (v e))
  have h4 (i j : I) := mass_condition hab S (sum_mem fun k (_ : k ∈ outside a b) =>
    sum_mem fun l (_ : l ∈ outside a b) => mul_mem (mul_mem (hw i k) (hw j l))
      (visible_pderiv (visible_pderiv hB (j, l)) (i, k))) (pairing a b i j)
  dsimp only [rest]
  simp only [mass_sub, mass_add, mass_sum]
  simp only [remainder, total_sub, total_add]
  simp only [S] at h1 h2 h3 h4
  rw [total_sum, total_sum, total_sum, total_sum]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [total_sum]
    exact Finset.sum_congr rfl fun k _ => h1 i k
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [total_sum]
    exact Finset.sum_congr rfl fun j _ => h2 i j
  · exact Finset.sum_congr rfl fun e _ => h3 e
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [total_sum]
    exact Finset.sum_congr rfl fun j _ => h4 i j

/-- The square of the conditional drift. -/
theorem rest_le_flux (hab : a ≠ b) (hB : B ∈ visible I a b) (hψ : ψ ∈ visible I a b)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) :
    mass (act a u v J h B) (rest hab u v J h B ψ) ≤
      mass (act a u v J h B) (flux hab (act a u v J h B) ψ ^ 2) := by
  let S := act a u v J h B
  let q := charge a b h (fun i k => pderiv (i, k) ψ)
  let g := reduced a b u v J B (fun i k => pderiv (i, k) ψ)
  have hw (i : I) (k : Fin N) : pderiv (i, k) ψ ∈ visible I a b := visible_pderiv hψ _
  have hq : q ∈ visible I a b := charge_visible hw
  have hg (i : I) : g i ∈ visible I a b := reduced_visible hB hw i
  let G : C(I → Spin N, ℝ) := evC (q ^ 2) - ∑ i, condition hab S (evC (X (i, a))) * evC (2 * q * g i) +
    ∑ i, ∑ j, condition hab S (evC (pairing a b i j)) * evC (g i * g j)
  have h2 : (2 : Poly I N) ∈ visible I a b := by
    have := (visible I a b).algebraMap_mem 2
    rwa [map_ofNat] at this
  have hG : mass S G = total S (remainder a b u v J h B ψ) := by
    rw [← total_square hab hB hψ]
    simp only [G, mass_add, mass_sub, mass_sum]
    simp only [mass_condition hab S (mul_mem (mul_mem h2 hq) (hg _)),
      mass_condition hab S (mul_mem (hg _) (hg _))]
    rw [mass_ev, total_add, total_sub, Finset.mul_sum, total_sum, total_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
    · exact Finset.sum_congr rfl fun i _ => congrArg _ (by ring)
    · exact Finset.sum_congr rfl fun i _ => (total_sum _ _ _).symm
  rw [mass_rest hab hB hψ, ← hG]
  refine mass_mono S fun σ => ?_
  have hf := flux_eq (u := u) (v := v) (J := J) (h := h) hab hB hψ σ
  have hd := Plane.split_sum_le (a := a) (b := b) (u := u) (v := v) hJ hh σ fun i => ev (g i) σ
  have hG' : G σ = ev q σ ^ 2 - ∑ i, magnet a b u v J h σ i * (2 * ev q σ * ev (g i) σ) +
      ∑ i, ∑ j, split a b u v J h σ i j * (ev (g i) σ * ev (g j) σ) := by
    have h2' : ev (2 : Poly I N) σ = 2 := map_ofNat _ 2
    simp only [G, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.sum_apply,
      ContinuousMap.mul_apply, evC_apply, ev_mul, ev_pow, h2', S, condition_first hab hB,
      condition_pairing hab hB]
  rw [ContinuousMap.pow_apply, hf, hG']
  have e1 : ∑ i, magnet a b u v J h σ i * (2 * ev q σ * ev (g i) σ) =
      2 * ev q σ * ∑ i, ev (g i) σ * magnet a b u v J h σ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ j, split a b u v J h σ i j * (ev (g i) σ * ev (g j) σ) =
      ∑ i, ∑ j, ev (g i) σ * ev (g j) σ * split a b u v J h σ i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e3 : ∑ i, magnet a b u v J h σ i * ev (g i) σ =
      ∑ i, ev (g i) σ * magnet a b u v J h σ i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, e2]
  change _ ≤ (ev q σ - ∑ i, magnet a b u v J h σ i * ev (g i) σ) ^ 2
  rw [e3]
  nlinarith only [hd]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
