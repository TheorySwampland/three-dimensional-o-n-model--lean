module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallMoment

/-! Reflection controls one factor on the plane. The opposite
factor may be replaced in its predicted norm by a finite list of
insertions, with no joint microscopic bound on that list. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {A D H : Set Site} {X Y : Reading} {r : ℕ} {Z : Fin r → Reading}

theorem Resets.predict_product (hr : Resets A H) (hd : D ∩ A ⊆ H)
    {C B : ℝ} (hx : TestBound X C) (ha : DependsOn X A)
    (hy : TestBound Y B) (hb : DependsOn Y D) :
    (∫ σ, X σ * Y σ ∂vacuum) = ∫ σ, predictOld H X σ * predictOld H Y σ ∂vacuum := by
  have hu := projected_test H hy
  exact (hr.pair hd hx.1 hy.1 ha hb ((hx.mul hy).integrable _)).trans
    (projected_integral (hx.integrable _) hu.1 (predictOld_on ..) ((hx.mul hu).integrable _))

theorem prediction_gap {B : ℝ} (hx : TestBound X B)
    (hy : ∃ C, TestBound Y C) (hz : ∀ k, ∃ C, TestBound (Z k) C) :
    |(∫ σ, X σ * Y σ ∂vacuum) - ∑ k, ∫ σ, X σ * Z k σ ∂vacuum| ≤
      Real.sqrt (∫ σ, X σ ^ 2 ∂vacuum) *
        Real.sqrt (∫ σ, (Y σ - ∑ k, Z k σ)^2 ∂vacuum) := by
  obtain ⟨C,hC⟩ := hy
  choose K hK using hz
  have hs : TestBound (fun σ => ∑ k, Z k σ) (∑ k, K k) := by
    refine ⟨Finset.measurable_fun_sum _ fun k _ => (hK k).1,fun σ => ?_⟩
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => (hK k).2 σ)
  have ht : TestBound (fun σ => Y σ - ∑ k, Z k σ) (C + ∑ k, K k) :=
    ⟨hC.1.sub hs.1,fun σ => (abs_sub _ _).trans (add_le_add (hC.2 σ) (hs.2 σ))⟩
  have he := OrderedPhase.Wick.abs_integral_mul_le_sqrt (f := X)
    (g := fun σ => Y σ - ∑ k, Z k σ) (ρ := vacuum)
    (by simp_rw [sq]; exact (hx.mul hx).integrable _)
    (by simp_rw [sq]; exact (ht.mul ht).integrable _)
  rw [show (fun σ => X σ * (Y σ - ∑ k, Z k σ)) =
      (fun σ => X σ * Y σ - X σ * ∑ k, Z k σ) from funext fun _ => mul_sub ..,
    integral_sub ((hx.mul hC).integrable _) ((hx.mul hs).integrable _)] at he
  simp_rw [Finset.mul_sum] at he
  rwa [integral_finsetSum _ (fun k _ => (hx.mul (hK k)).integrable _)] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
