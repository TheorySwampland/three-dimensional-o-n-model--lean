module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Definition

/-! A bounded test of a protected annulus sees exactly the free
punctured law after both cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Trim

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (crossing mem_crossing crossing_disjoint crossing_ends box_subset)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (punctured)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Wall (Observable vacuum)
open Delete.Source (density density_nonneg free far)

variable {t L : ℕ}

def region (t L : ℕ) : Finset Site := box L \ box (8*t)

theorem inner : (region t L : Set Site) ⊆ far (4*t) := by
  intro x hx
  have hn := not_le.mp (mt Critical.mem_box_norm.mpr (Finset.mem_sdiff.mp hx).2)
  change 3 * (↑(4*t : ℕ) : ℝ) ≤ 2 * ‖x‖
  push_cast at hn ⊢
  linarith only [hn, Nat.cast_nonneg (α := ℝ) t]

theorem outer : region t L ⊆ box (4*L / 2) :=
  Finset.sdiff_subset.trans (box_subset (by omega))

theorem middle : region t L ⊆ box (4*L) \ box (4*t) := by
  intro x hx
  obtain ⟨hl, ht⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨box_subset (by omega) hl, fun h => ht (box_subset (by omega) h)⟩

theorem factor_inside (ht : 1 ≤ t) (hL : 4*t ≤ L) :
    DependsOn (density (4*t)) (box (4*L / 2) : Set Site) :=
  (Door.factor_depends (XY.freeState betaChi)
    (fun _ he => crossing_ends (r := 4*t) he)).mono
      (Finset.coe_subset.mpr (box_subset (by omega)))

theorem free_bound (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {t L : ℕ}, 1 ≤ t → 4*t ≤ L → ∀ H : Observable,
      DependsOn H (region t L : Set Site) → (∀ σ, 0 ≤ H σ) →
      (∫ σ, density (4*t) σ * H σ ∂free (4*L)) ≤
        C * ∫ σ, H σ ∂(punctured t (4*L)).toMeasure := by
  obtain ⟨C, hC, h⟩ := price ht
  refine ⟨C, hC, ?_⟩
  intro t L ht hL H hd hn
  have ha : DependsOn (density (4*t) * H) (box (4*L / 2) : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (factor_inside ht hL he)
      (hd.mono (Finset.coe_subset.mpr outer) he)
  have he := Door.integral_cut_free free_at_chi H.continuous
    (hd.mono (Finset.coe_subset.mpr middle)) (H := fun _ => 1)
    continuous_const (fun _ _ => rfl)
  simp only [mul_one, Door.integral_factor] at he
  change (∫ σ, (density (4*t) * H) σ ∂free (4*L)) ≤
    C * ∫ σ, H σ ∂(volumeLaw betaChi (box (4*L) \ box (4*t)) 0 (Stress.Fixed.exterior 0)).toMeasure
  rw [← Delete.Source.density_free ha, ← he, ← integral_const_mul]
  have hi := Wall.integrable (density (4*L) * (density (4*t) * H))
  have hj := (Wall.integrable (H * Delete.Cover.density
    (crossing (box (4*L) \ box (4*t))))).const_mul C
  refine integral_mono hi hj fun σ => ?_
  change density (4*L) σ * (density (4*t) σ * H σ) ≤
    C * (H σ * Door.factor (XY.freeState betaChi) (crossing (box (4*L) \ box (4*t))) σ)
  rw [mul_left_comm, ← mul_assoc, mul_comm (H σ), ← mul_assoc C]
  exact mul_le_mul_of_nonneg_right (h ht (by omega : 2*t ≤ L) σ) (hn σ)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
