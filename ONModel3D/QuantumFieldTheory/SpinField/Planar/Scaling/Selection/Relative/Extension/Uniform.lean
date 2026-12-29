module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Closed
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Positivity

/-! A common analytic radius for a bounded set of scalar readings.
The representatives are selected one at a time. A linear or continuous
section of the quotient map is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open MvPowerSeries Selection.Valuation Selection.Projection
open UniqueCFT.Rigidity.Approx (convergent Conv)

variable {ι : Type} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → Formal ι} {p : E →ₗ[ℝ] Formal ι}

omit [Fintype ι] in
private theorem estimate {q : Formal ι} (h : Conv q) :
    ∃ k : ℕ, ∀ d, ‖coeff d q‖ ≤ (k+1:ℝ) * (k+1:ℝ)^d.degree := by
  obtain ⟨r,hr,M,hm⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt (max M r⁻¹)
  have h₁ : M ≤ (k+1:ℝ) :=
    (le_max_left _ _).trans (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  have h₂ : r⁻¹ ≤ (k+1:ℝ) :=
    (le_max_right _ _).trans (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨k,fun d => ?_⟩
  have hd := hm {d}
  rw [Finset.sum_singleton] at hd
  refine le_trans ?_ (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ d.degree)
    (by positivity) (by positivity))
  rwa [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hr d.degree)]

omit [Fintype ι] in
private theorem subtract {B : (ι →₀ ℕ) → ℝ} {t : ℝ} (ht : 0 < t)
    {u v : E} (hu : Admits F B (p u)) (hv : Admits F B (p (u + t • v))) :
    Admits F (fun d => t⁻¹ * (B d + B d)) (p v) := by
  obtain ⟨q,hq,h₁⟩ := hu
  obtain ⟨r,hr,h₂⟩ := hv
  have hm := sub_mem hr hq
  rw [map_add,map_smul,sub_sub_sub_comm,add_sub_cancel_left] at hm
  refine ⟨t⁻¹ • (r-q),?_,fun d => ?_⟩
  · have he := (forceIdeal F).restrictScalars ℝ |>.smul_mem t⁻¹ hm
    rwa [smul_sub,inv_smul_smul₀ ht.ne'] at he
  rw [LinearMap.map_smul_of_tower,map_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (h₂ d) (h₁ d)))
    (inv_nonneg.mpr ht.le)

variable [CompleteSpace E]

theorem uniform (hc : ∀ d, Continuous fun x => coeff d (p x))
    (h : ∀ x, ∃ q : convergent ι, p x - inclusion ι q ∈ forceIdeal F) :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ x, ‖x‖ ≤ 1 →
      Admits F (fun d => C * D^d.degree) (p x) := by
  let B (k : ℕ) (d : ι →₀ ℕ) := (k+1:ℝ) * (k+1:ℝ)^d.degree
  let S := fun k => {x | Admits F (B k) (p x)}
  have hs : (⋃ k, S k) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨q,hq⟩ := h x
    obtain ⟨k,hk⟩ := estimate q.property
    exact Set.mem_iUnion.mpr ⟨k,q.val,hq,hk⟩
  obtain ⟨k,u,hu⟩ := nonempty_interior_of_iUnion_of_closed
    (fun k => closed_admits F hc (B k)) hs
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  let t := r/2
  have ht : 0 < t := half_pos hr
  refine ⟨t⁻¹ * ((k+1:ℝ)+(k+1:ℝ)),by positivity,k+1,by positivity,fun x hx => ?_⟩
  have hm : u + t • x ∈ Metric.ball u r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le hx).trans_lt (half_lt_self hr)
  have he := subtract (p := p) ht (B := B k) (F := F) (u := u) (v := x)
    (interior_subset hu) (hb hm)
  simpa only [B,mul_assoc,add_mul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
