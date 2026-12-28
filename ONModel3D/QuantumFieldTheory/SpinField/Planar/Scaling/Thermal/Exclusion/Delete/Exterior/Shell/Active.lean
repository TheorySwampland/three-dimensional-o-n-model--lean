module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Hierarchy

/-! The transported insertion has a single reciprocal-distance bound.
Its support and this constant are uniform in the full stress history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux (specialField special_smooth)
open MeasureTheory

variable {S : Finset (Point 2)} {x y : Point 2} {A D t ρ : ℝ}

def cost (A D : ℝ) := D * ((1 + A*D)*A + (A*D)*A)

theorem kernel_bound (ha : ∀ (S : Finset (Point 2)) (y : Point 2),
    ‖fderiv ℝ (cutoff S) y‖ ≤ A) (hD : ‖specialField y 2‖ ≤ D)
    (hρ : 1 ≤ ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) (S : Finset (Point 2)) (j : Entry) :
    |kernel S ρ t y j| ≤ cost A D / ρ := by
  have hr := zero_lt_one.trans_le hρ
  have hv := velocity_le hD hr
  have hv' := hv.trans (div_le_self ((norm_nonneg _).trans hD) hρ)
  have hj : |velocity ρ y j.1| ≤ D/ρ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (velocity ρ y) _).trans hv
  have hh : ‖fderiv ℝ base y‖ ≤ A := by rw [base_eq]; exact ha _ _
  rw [kernel,abs_mul]
  exact (mul_le_mul hj (minor_le hh (ha S y) hv' ht (axis_le j.2))
    (abs_nonneg _) ((abs_nonneg _).trans hj)).trans_eq (by unfold cost; ring)

theorem active :
    ∃ L > (0:ℝ), ∀ ρ ≥ (1:ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∀ s : List (Point 2 × Entry), ∀ μ : Measure (Point 2),
        Packing.Active μ fraction (L/ρ) s (kernel (Packing.sites s) ρ t) := by
  obtain ⟨A,hA,ha⟩ := gradient (Point 2)
  obtain ⟨D,hD,hd⟩ := speed
  refine ⟨(Fintype.card Entry:ℝ)*cost A D,by unfold cost; positivity,
    fun ρ hr t ht s μ => ?_⟩
  refine .of_forall fun y => ⟨?_,fun hn => kernel_zero hn ρ t⟩
  by_cases hy : y ∈ region (Point 2)
  · refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      kernel_bound ha (hd y hy) hr ht (Packing.sites s) j).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc]
  simp only [kernel_outside hy,abs_zero,Finset.sum_const_zero]
  have := zero_lt_one.trans_le hr
  unfold cost
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
