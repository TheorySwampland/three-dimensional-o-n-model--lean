module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniformly bounded radial readings are weakly continuous
as soon as their pairings with every smooth window are continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open Spherical (labels smooth point Weak smooth_dense smooth_pair_limit weak_labels)
open Network.Flow.Cut (Combination evaluate_single norm_of_pair)

variable [l.IsCountablyGenerated]
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hi : ∀ᶠ i in l, (magneticExtension (k i)).IsConformal (fun _ => δ i))
    (hb : CompactBound l k δ)
    (hp : ∀ x y : Combination, Tendsto
      (fun i => ⟪labels (k i) (δ i) x,labels (k i) (δ i) y⟫) l
        (𝓝 ⟪labels K Δ x,labels K Δ y⟫))

include hc hi hb hp

variable {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ}

theorem SmoothLimit.label (h : SmoothLimit l v v₀) (hC : ∀ᶠ i in l, ‖v i‖ ≤ C)
    (x : Combination) :
    Tendsto (fun i => ⟪v i,labels (k i) (δ i) x⟫) l (𝓝 ⟪v₀,labels K Δ x⟫) := by
  let B := max C ‖v₀‖ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    ((norm_nonneg _).trans (le_max_right _ _)) one_pos
  have h₁ : C ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h₂ : ‖v₀‖ ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε/3/B
  have hη : 0 < η := by unfold η; positivity
  have hη' : B * η = ε/3 := mul_div_cancel₀ _ hB.ne'
  obtain ⟨p,h₀,ht⟩ := approximate hc hi hb hp x hη
  filter_upwards [ht,hC,Metric.tendsto_nhds.mp (h.smooth p) (ε/3) (by positivity)]
    with i h₃ h₄ h₅
  have ha : dist ⟪v i,labels (k i) (δ i) x⟫ ⟪v i,Spherical.smooth (k i) (δ i) p⟫ ≤ ε/3 := by
    rw [Real.dist_eq,← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans
      ((mul_le_mul (h₄.trans h₁) h₃ (norm_nonneg _) hB.le).trans_eq hη')
  have hq : dist ⟪v₀,Spherical.smooth K Δ p⟫ ⟪v₀,labels K Δ x⟫ ≤ ε/3 := by
    rw [dist_comm,Real.dist_eq,← inner_sub_right]
    exact (abs_real_inner_le_norm ..).trans
      ((mul_le_mul h₂ h₀.le (norm_nonneg _) hB.le).trans_eq hη')
  exact (dist_triangle _ ⟪v i,Spherical.smooth (k i) (δ i) p⟫ _).trans_lt
    ((add_le_add ha (dist_triangle _ ⟪v₀,Spherical.smooth K Δ p⟫ _)).trans_lt (by linarith only [hq,h₅]))

theorem SmoothLimit.weak (h : SmoothLimit l v v₀) (hC : ∀ᶠ i in l, ‖v i‖ ≤ C) :
    Weak l v v₀ := by
  refine ⟨⟨C,hC⟩,fun w => ?_⟩
  have he := h.label hc hi hb hp hC (Finsupp.single w 1)
  simpa only [labels,evaluate_single,one_smul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
