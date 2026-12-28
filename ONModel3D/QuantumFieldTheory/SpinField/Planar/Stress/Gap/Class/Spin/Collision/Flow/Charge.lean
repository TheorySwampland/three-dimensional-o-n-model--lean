module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Flow.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total

/-! A linear combination of the dilation and the special velocities
may be evaluated at each center separately. Its total charge vanishes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Tier.Ward (Velocity)
open Tower.Charge (charge Isolates Total)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ} {ι : Type}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {τ : Fin 3 × Fin 3 → ι}
    {m : ℕ} {y : Config 2 m} {i : Fin m} {g : Point 2 → ℝ}

theorem charge_expansion (h : PointSource.Joint ν Y H) (l : Fin m → ι)
    (hy : Function.Injective y) (hg : Isolates y i g) (p b : Point 2) (c : ℝ) :
    charge H τ l y (fun w => (c • Velocity.D.field + drift b) (w-p)) g =
      c * charge H τ l y (fun w => Velocity.D.field (w-p)) g +
        ∑ a, b a * charge H τ l y (fun w => (Velocity.K a).field (w-p)) g := by
  obtain ⟨L,hL⟩ := Tower.Charge.linear h τ l hy hg.smooth hg.compact hg.flat p
  have hs : ContDiff ℝ ∞ (c • Velocity.D.field + drift b) :=
    (Velocity.D.smooth.const_smul c).add (drift_smooth b)
  rw [← hL _ hs,map_add,map_smul,hL _ Velocity.D.smooth,drift_form,map_sum,smul_eq_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_smul,hL _ (Velocity.K a).smooth,smul_eq_mul]

theorem field_total (h : PointSource.Joint ν Y H) (ht : Total H τ)
    (l : Fin m → ι) (hy : Function.Injective y)
    {g : Fin m → Point 2 → ℝ} (hg : ∀ i, Isolates y i (g i)) (z : Point 2) :
    (∑ i, charge H τ l y (field z) (g i)) = 0 := by
  have he (i : Fin m) : charge H τ l y (field z) (g i) =
      charge H τ l y Velocity.D.field (g i) +
        ∑ a, inversion z a * charge H τ l y (Velocity.K a).field (g i) := by
    simpa only [one_smul,one_mul,sub_zero,field_form] using
      charge_expansion (τ := τ) h l hy (hg i) 0 (inversion z) 1
  simp only [he,Finset.sum_add_distrib]
  rw [ht.sum h l hy .D hg,zero_add,Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => by rw [← Finset.mul_sum,ht.sum h l hy (.K a) hg,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin.ShellFlow
end
