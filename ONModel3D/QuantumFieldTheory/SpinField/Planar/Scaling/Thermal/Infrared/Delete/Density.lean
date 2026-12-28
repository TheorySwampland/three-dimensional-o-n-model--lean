module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Collar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Normalize the reciprocal wall weight in the target cube. A pinning
estimate on the punctured collar bounds the change of normalization in
a larger exterior. Both statements hold on the original lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete

open Collision MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Stress.Fixed.Construction
open Stress.Fixed.Gap.Arm (window)
open Stress.Fixed.Construction.WallGate Stress.Fixed.Construction.WallGate.Angle
open Stress.Fixed.Gap.Arm (window_mono window_wall collar_family)

variable {β A : ℝ} {t s n k L : ℕ} {X : Observable}

def density (β : ℝ) (t s k : ℕ) : Observable :=
  ⟨fun σ => mass β t k / middle β t s σ, continuous_const.div
    (middle β t s).continuous (fun σ => (middle_pos β t s σ).ne')⟩

theorem density_pos (β : ℝ) (t s k : ℕ) (σ : SpinConfiguration 2) :
    0 < density β t s k σ := div_pos (mass_pos ..) (middle_pos ..)

theorem density_wall (β : ℝ) (h : 4*t+1 < s) (k : ℕ) :
    DependsOn (density β t s k) (cubeWall s : Set Site) :=
  fun _ _ he => congrArg (mass β t k / ·) (middle_wall β h he)

theorem density_integral (β : ℝ) (h : 4*t+1 < s) (hn : s ≤ n)
    (k : ℕ) (hx : DependsOn X (cubeWall s : Set Site)) :
    mass β t n * (∫ σ, density β t s k σ * X σ ∂(punctured β t n).toMeasure) =
      mass β t k * ∫ σ, X σ ∂(XY.freeLaw β (box n)).toMeasure := by
  have hu : DependsOn (density β t s k * X) (cubeWall s : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (density_wall β h k he) (hx he)
  have he := (middle_integral β h hn hu).symm
  have hf (σ) : (density β t s k * X) σ * middle β t s σ = mass β t k * X σ := by
    change mass β t k / middle β t s σ * X σ * middle β t s σ = _
    rw [mul_right_comm, div_mul_cancel₀ _ (middle_pos ..).ne']
  simp only [hf, integral_const_mul] at he
  exact he

theorem density_normalized (β : ℝ) (h : 4*t+1 < s) (hn : s ≤ n)
    (hx : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, density β t s n σ * X σ ∂(punctured β t n).toMeasure) =
      ∫ σ, X σ ∂(XY.freeLaw β (box n)).toMeasure :=
  mul_left_cancel₀ (mass_pos β t n).ne' (density_integral β h hn n hx)

theorem density_factor (β : ℝ) (h : 4*t+1 < s) (hn : s ≤ n)
    (k : ℕ) (hx : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, density β t s k σ * X σ ∂(punctured β t n).toMeasure) =
      (∫ σ, density β t s k σ ∂(punctured β t n).toMeasure) *
        ∫ σ, X σ ∂(XY.freeLaw β (box n)).toMeasure := by
  have he := density_integral β h hn k (X := 1) (fun _ _ _ => rfl)
  simp only [ContinuousMap.one_apply, mul_one, integral_const, probReal_univ, one_smul] at he
  apply mul_left_cancel₀ (mass_pos β t n).ne'
  rw [density_integral β h hn k hx, ← mul_assoc, he]

/-- The punctured cube has no retained component inside the inner wall. -/
def Collar (β : ℝ) (t L : ℕ) (A : ℝ) : Prop :=
  Cost β (window t (4*L)) (window t L) (cubeWall (4*L)) A

theorem collar (h : Current.BoundedTwist) :
    ∃ A > (0 : ℝ), ∀ β, 0 ≤ β → β ≤ betaChi → ∀ t L : ℕ, 4*t < L → Collar β t L A := by
  obtain ⟨C, _, hc⟩ := uniformCross_inner_all h
  refine ⟨Real.exp (2*C), Real.exp_pos _, fun β hβ hβ' t L ht => ?_⟩
  have hd := cube_disjoint (by omega : 0 < L)
  have hm : UniformCross (window t (4*L)) (window t L) (cubeWall (4*L)) C := by
    intro w hw
    refine le_trans ?_ (hc L (by omega) w hw)
    refine latticeCross_mono Finset.sdiff_subset (supported_nonneg _ _ hw.le)
      (supported_nonneg _ _ hw.le) (supported_nonneg _ _ hw.le) (supported_nonneg _ _ hw.le)
      (supported_disjoint _ (fun _ hx => Finset.disjoint_left.mp hd hx)) ?_ (fun _ => le_rfl)
    exact fun x => supported_mono Finset.sdiff_subset hw.le x
  exact hm.cost_le (hd.mono_left Finset.sdiff_subset) hβ hβ'

theorem density_bound (hβ : 0 ≤ β) (hA : 0 < A) (ha : Collar β t L A)
    (h : 4*t+1 < s) (hs : s ≤ L) (hn : 4*L ≤ n) :
    (∫ σ, density β t s (4*L) σ ∂(punctured β t n).toMeasure) ≤ A := by
  have hu : cubeWall s ⊆ window t L :=
    (window_wall (by omega)).trans (window_mono t hs)
  have hv := (wall_nonempty (by omega : 1 ≤ s)).mono (hu.trans (window_mono t (by omega : L ≤ n)))
  let o : ↥(window t n) := Classical.choice hv.to_subtype
  let F := density β t s (4*L)
  have he := (collar_family (by omega : 4*t < L) hn).estimate hβ o
    (C := fun _ => A) (F := fun _ => F) (fun _ => hA) (fun _ => ha) (fun _ => F.continuous)
    (fun _ σ => (density_pos _ _ _ _ σ).le)
    (fun _ => (density_wall β h _).mono (Finset.coe_subset.mpr hu))
  simp only [Fintype.prod_unique] at he
  have hf := density_normalized β h (by omega : s ≤ 4*L) (X := 1) (fun _ _ _ => rfl)
  simp only [ContinuousMap.one_apply, mul_one, integral_const, probReal_univ, one_smul] at hf
  refine le_trans (b := A * ∫ σ, F σ ∂(punctured β t (4*L)).toMeasure) ?_ ?_
  · simp only [punctured, XY.freeLaw, ContactGrid.aligned_exterior]
    exact he
  · exact (congrArg (A * ·) hf).trans_le (mul_one A).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Delete
end
