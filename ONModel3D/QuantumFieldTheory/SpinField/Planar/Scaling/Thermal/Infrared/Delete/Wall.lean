module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Cut
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Cancel
import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! In a heated finite cube every exterior reading factors through an exact
wall update. The same positive wall function represents an interior deletion
for every outer radius, with only the normalization changing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete

open Critical Collision MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction (cubeWall)

variable {β : ℝ} {t s n : ℕ} {X Y : Observable}

def punctured (β : ℝ) (t n : ℕ) : State :=
  XY.freeLaw β (box n \ box (4*t))

def mass (β : ℝ) (t n : ℕ) : ℝ :=
  ∫ σ, hole β (box (4*t)) σ ∂(XY.freeLaw β (box n)).toMeasure

def middle (β : ℝ) (t s : ℕ) : Observable :=
  predict β s (hole β (box (4*t)))

private theorem pos (β : ℝ) (I : Finset Site) (ν : State) :
    0 < ∫ σ, hole β I σ ∂ν.toMeasure := by
  have hi := (hole β I).continuous.integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun σ => (hole_pos β I σ).le) hi,
    show Function.support (hole β I) = Set.univ from
      Set.eq_univ_of_forall fun σ => (hole_pos β I σ).ne']
  simp

theorem mass_pos (β : ℝ) (t n : ℕ) : 0 < mass β t n := pos _ _ _

theorem middle_pos (β : ℝ) (t s : ℕ) (σ : SpinConfiguration 2) :
    0 < middle β t s σ := by
  change 0 < resample β _ _ σ
  rw [← integral_updateLaw]
  exact pos _ _ _

theorem wall (β : ℝ) (hs : 0 < s) (hx : DependsOn X (box (s-1) : Set Site)) :
    DependsOn (predict β s X) (cubeWall s : Set Site) := by
  obtain ⟨F, hF⟩ := Stiffness.Decouple.exists_observe hx
  rw [← hF]
  refine (Stiffness.Window.dependsOn_resample β (Finset.Subset.refl _) F).mono ?_
  exact Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff
    ((Activation.neighborhood_box _).trans (Cut.box_subset (by omega))) (Finset.Subset.refl _))

theorem middle_wall (β : ℝ) (h : 4*t+1 < s) :
    DependsOn (middle β t s) (cubeWall s : Set Site) :=
  wall β (by omega) ((hole_support β _).mono (Finset.coe_subset.mpr
    ((Activation.neighborhood_box _).trans (Cut.box_subset (by omega)))))

theorem exterior (β : ℝ) (hs : 0 < s) (hn : s ≤ n)
    (X : Observable) (hy : DependsOn Y (cubeWall s : Set Site)) :
    (∫ σ, X σ * Y σ ∂(XY.freeLaw β (box n)).toMeasure) =
      ∫ σ, predict β s X σ * Y σ ∂(XY.freeLaw β (box n)).toMeasure := by
  have hb : neighborhood (box (s-1)) ⊆ box n :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have he (σ η) : Y (fillRegion (box (s-1)) σ η) = Y σ := by
    refine hy fun x hx => ?_
    exact dite_eq_right (Finset.mem_sdiff.mp hx).2
  have hu := integral_resample_of_interior β hb 0 XY.aligned (X * Y)
  simp only [ExternalField.resample_mul_exterior β _ X Y he] at hu
  exact hu

theorem middle_integral (β : ℝ) (h : 4*t+1 < s) (hn : s ≤ n)
    (hx : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, X σ * middle β t s σ ∂(XY.freeLaw β (box n)).toMeasure) =
      mass β t n * ∫ σ, X σ ∂(punctured β t n).toMeasure := by
  have hb : neighborhood (box (4*t)) ⊆ box n :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have hi : cubeWall s ⊆ box n \ box (4*t) :=
    Finset.sdiff_subset_sdiff (Cut.box_subset hn) (Cut.box_subset (by omega))
  have he := integral_hole β hb X.continuous.measurable (hx.mono (Finset.coe_subset.mpr hi))
  simp only [mul_comm (X _)] at he ⊢
  exact (exterior β (by omega) hn _ hx).symm.trans he

/-- The positive wall dual bound before any comparison of punctured
measures. It applies to signed probes without a sup-norm estimate. -/
theorem cap {C : ℝ} (hβ : 0 ≤ β) (hC : 0 < C) (hp : Pinning β t C)
    (ht : 0 < t) (hs : 8*t < s) (hn : s ≤ n)
    (hx : DependsOn X (box (t-1) : Set Site)) (hy : DependsOn Y (cubeWall s : Set Site))
    (hy₀ : ∀ σ, 0 ≤ Y σ) :
    (∫ σ, |predict β s X σ| * Y σ ∂(XY.freeLaw β (box n)).toMeasure) ≤
      C * C * freePrediction β t X * ∫ σ, Y σ ∂(punctured β t n).toMeasure := by
  let F := predict β t X
  have hf : DependsOn F (box t : Set Site) :=
    (wall β ht hx).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hg : cubeWall s ⊆ box n \ box (8*t) :=
    Finset.sdiff_subset_sdiff (Cut.box_subset hn) (Cut.box_subset (by omega))
  have hu := hp.product hβ hC ht (by omega : 8*t ≤ n) hf (hy.mono (Finset.coe_subset.mpr hg))
  simp only [abs_of_nonneg (hy₀ _), ← mul_assoc] at hu
  have he := exterior β (by omega) hn |F| hy
  have ha (σ) : |predict β s X σ| ≤ predict β s |F| σ := by
    rw [← predict_predict β X (by omega : t ≤ s)]
    change |resample β _ F σ| ≤ resample β _ |F| σ
    rw [← integral_updateLaw, ← integral_updateLaw]
    exact abs_integral_le_integral_abs
  refine le_trans ?_ hu
  change _ ≤ ∫ σ, |F| σ * Y σ ∂(XY.freeLaw β (box n)).toMeasure
  rw [he]
  exact integral_mono
    (((predict β s X).continuous.abs.mul Y.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((predict β s |F|).continuous.mul Y.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun σ => mul_le_mul_of_nonneg_right (ha σ) (hy₀ σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete
end
