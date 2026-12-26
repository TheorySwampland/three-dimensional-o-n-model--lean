module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Identify
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Color
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Permutation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word

/-! Off the coincidence locus the ordinary part of any simultaneous
limit integrates to the magnetic moments of the given law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Basic Critical Scaling Scaling.Collision NonGaussian MeasureTheory QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
  {K : Kernel}

theorem reads (h : Magnetic ν S z μ Δ) (hl : Basic.PairLimit (spin ν z) α K) :
    ReadsSpin μ K := by
  obtain ⟨M,W,hr⟩ := h.reconstructs
  obtain ⟨D,hk,_⟩ := FirstZero.Ball.exists_analytic hr
  intro n p f hf hd
  have hp := hasProducts_limit h.limit
  obtain ⟨hi, he⟩ := Pointwise.integral hp hr.1 hk p f hf hd
  have ht : (fun x => K (spinWord p x) * ∏ i, (f i (x i) : ℂ)) =
      fun x => combine D p x * ∏ i, (f i (x i) : ℂ) := by
    funext x
    by_cases hx : Function.Injective x
    · rw [spin_identity hl p x hx, identify h hr.1 hk p hx]
    · obtain ⟨i,j,hx,hij⟩ := Function.not_injective_iff.mp hx
      have hz : ∏ i, (f i (x i) : ℂ) = 0 := by
        by_cases hy : f i (x i) = 0
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hy, Complex.ofReal_zero])
        have hf' : f j (x j) = 0 := by
          by_contra hz
          exact Set.disjoint_left.mp (hd hij) (subset_tsupport _ hy)
            (hx.symm ▸ subset_tsupport _ hz)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hf', Complex.ofReal_zero])
      rw [hz,mul_zero,mul_zero]
  refine ⟨probe_integrable hp p f,?_,?_⟩
  · exact ht.symm ▸ hi
  · exact he.trans (congrArg (fun g : Config 2 n → ℂ => ∫ x, g x) ht.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
