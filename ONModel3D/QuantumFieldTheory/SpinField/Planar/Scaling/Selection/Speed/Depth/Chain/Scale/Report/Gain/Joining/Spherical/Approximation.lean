module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Weak

/-! At a fixed height, weak point pairings and ordinary fourth moments produce bounded tests in the physical probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Network.Flow
open Multiple.Expansion.Window (Table)
open scoped Topology

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {G : I → Reference.Source}

def boundedTest (Q : FieldLaw 2) (K : Kernel 2) (Δ : ℝ)
    (X : Field 2 → ℝ) (v : Hall K Δ) : Prop :=
  ∀ s : Data Q K Δ, Test s X v

/-- Uniformity is required separately at each fixed polynomial. -/
def Fourth (l : Filter I) (P : I → FieldLaw 2) : Prop :=
  ∀ w : Polynomial, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, Table.fourth (P i) (tables w) ≤ C

theorem approximation (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hr : ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hm : Fourth l P)
    (hp : ∀ x y : Cut.Combination,
      Tendsto (fun i => ⟪labels (k i) (δ i) x,labels (k i) (δ i) y⟫) l
        (𝓝 ⟪labels K Δ x,labels K Δ y⟫)) :
    Cut.Window l (fun i => labels (k i) (δ i)) (labels K Δ)
      (fun i => (P i).toMeasure) (fun i => boundedTest (P i) (k i) (δ i))
      (fun _ w => (tables w).value) (fun i => smooth (k i) (δ i)) (smooth K Δ) := by
  have hi := hr.mono fun _ h => h.2.conformal
  refine ⟨fun _ => smooth_dense hc _,fun p w => (weak_labels hp p).smooth_pair hc hi hb w,
    fun w => smooth_pair_limit hc hi hb hp w w,?_⟩
  intro w
  obtain ⟨C,hC,hb'⟩ := hm w
  refine ⟨C,hC,?_⟩
  filter_upwards [hr,hb'] with i h h'
  refine ⟨Table.fourth_integrable h.2.products _,h',fun L hL => ?_⟩
  obtain ⟨y,hy,he⟩ := clipping h.2 h.1 (tables_valid w) hL
  exact ⟨y,fun _ => hy,by rw [smooth_table]; exact he⟩

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
