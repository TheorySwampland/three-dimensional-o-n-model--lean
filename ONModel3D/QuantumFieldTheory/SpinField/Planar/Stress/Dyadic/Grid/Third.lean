module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Sample

/-! # A third ordered motion of the smooth window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


open Matrix
open scoped ContDiff

def thirdProfile (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y Z : Motion) (y : Point 2) : ℝ :=
  fderiv ℝ (orderedProfile W k g x Y Z) y (speed k x X y)

private theorem smooth_cross (F : Point 2 → Point 2)
    (hF : ContDiff ℝ ∞ F) (e : Point 2) : ContDiff ℝ ∞ (fun y => F y ⨯₃ e) := by
  apply contDiff_pi.mpr
  intro i
  simp only [cross_apply]
  fin_cases i <;> dsimp <;> fun_prop

theorem smooth_speed (k : ℝ) (x : Point 2) (X : Motion) :
    ContDiff ℝ ∞ (speed k x X) := by
  simp only [show speed k x X = fun y => -(k • velocity X x + y ⨯₃ X.2) from rfl]
  exact (contDiff_const.add (smooth_cross id contDiff_id X.2)).neg

theorem smooth_orderedProfile (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (Y Z : Motion) :
    ContDiff ℝ ∞ (orderedProfile W k g x Y Z) := by
  have hg := (orient g⁻¹).contDiff (n := ∞)
  have hY := hg.comp (smooth_speed k x Y)
  have hZ := hg.comp (smooth_speed k x Z)
  have hc := (smooth_cross _ (smooth_speed k x Y) Z.2).neg
  have h₁ := W.smooth.fderiv_right (m := ∞) (by simp)
  have h₂ := h₁.fderiv_right (m := ∞) (by simp)
  exact (((h₂.comp hg).clm_apply hY).clm_apply hZ).add
    ((h₁.comp hg).clm_apply (hg.comp hc))

theorem continuous_thirdProfile (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y Z : Motion) : Continuous (thirdProfile W k g x X Y Z) :=
  ((smooth_orderedProfile W k g x Y Z).continuous_fderiv (by simp)).clm_apply
    (continuous_speed k x X)

def thirdFunction (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y Z : Motion) : C(Point 2, ℝ) :=
  ⟨thirdProfile W k g x X Y Z, continuous_thirdProfile W k g x X Y Z⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
