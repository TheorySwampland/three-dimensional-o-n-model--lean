module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Definition

/-! Uniform approximation in the moving norms suffices to test against every weakly convergent sequence. This works for masks of arbitrary finite rank. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Network.Flow
open Network.Flow.Cut (Combination Label norm_of_pair)
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm flow_contract)
open scoped Topology


variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2}
    {v w : ∀ i, Hall (k i) (δ i)} {v₀ w₀ : Hall K Δ}
    {B p q d D : ℝ}


variable (u : Motion l P k δ Q K Δ)

theorem Strong.peel (h : ∀ ε > (0:ℝ),
    ∃ (w : ∀ i, Hall (k i) (δ i)) (w₀ : Hall K Δ), Strong l w w₀ ∧
      ‖v₀-w₀‖ < ε ∧ ∀ᶠ i in l, ‖v i-w i‖ ≤ ε)
    (hy : Weak l w w₀) : Tendsto (fun i => ⟪v i,w i⟫) l (𝓝 ⟪v₀,w₀⟫) := by
  obtain ⟨C,hC⟩ := hy.1
  let M := max C ‖w₀‖ + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos
    ((norm_nonneg _).trans (le_max_right _ _)) one_pos
  have h₁ : C ≤ M := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h₂ : ‖w₀‖ ≤ M := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε/3/M
  have hη : 0 < η := by unfold η; positivity
  have hη' : η * M = ε/3 := div_mul_cancel₀ _ hm.ne'
  obtain ⟨z,z₀,hz,hz₀,ht⟩ := h η hη
  filter_upwards [ht,hC,Metric.tendsto_nhds.mp (hz.test hy) (ε/3)
    (by positivity)] with i hi hc hh
  have ha : dist ⟪v i,w i⟫ ⟪z i,w i⟫ ≤ ε/3 := by
    rw [Real.dist_eq,← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hi (hc.trans h₁) (norm_nonneg _) hη.le).trans_eq hη')
  have hb : dist ⟪z₀,w₀⟫ ⟪v₀,w₀⟫ ≤ ε/3 := by
    rw [dist_comm,Real.dist_eq,← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hz₀.le h₂ (norm_nonneg _) hη.le).trans_eq hη')
  exact (dist_triangle _ ⟪z i,w i⟫ _).trans_lt
    ((add_le_add ha (dist_triangle _ ⟪z₀,w₀⟫ _)).trans_lt (by linarith only [hb,hh]))

include u in
theorem Strong.closure (hb : ∃ C, ∀ᶠ i in l, ‖v i‖ ≤ C)
    (h : ∀ ε > (0:ℝ),
    ∃ (w : ∀ i, Hall (k i) (δ i)) (w₀ : Hall K Δ), Strong l w w₀ ∧
      ‖v₀-w₀‖ < ε ∧ ∀ᶠ i in l, ‖v i-w i‖ ≤ ε) :
    Strong l v v₀ := by
  refine ⟨⟨hb,fun a => ?_⟩,fun {_ _} hy => Strong.peel h hy⟩
  have he := Strong.peel h (u.label (Finsupp.single a 1)).weak
  simpa only [labels,Cut.evaluate_single,one_smul] using he

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
