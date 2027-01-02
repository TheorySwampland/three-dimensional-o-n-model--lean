module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Reading

/-! The covariance with the extensive field can be estimated using finitely many ordinary perturbed posterior operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference PowerSeries WordJet
open Actual
open Actual.Update.Power (Pair Form extract)
open Actual.Jet (curve)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Potential.Posterior (Rule rule coefficient projection)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s n N : ℕ} {K : Channel (width m) A} {p : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (g v : ℕ → Pair A s)

private def Sampled (d : ℕ) (F : ℝ → ℝ) := HasDerivAt F (extract d 1 F) 0

private theorem Sampled.scale {d : ℕ} {F : ℝ → ℝ} (h : Sampled d F) (r : ℝ) :
    Sampled d (fun t => r • F t) := by
  have he : extract d 1 (fun t => r • F t) = r * extract d 1 F := by
    rw [extract,extract,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [Sampled,he]
  exact HasDerivAt.const_mul r h

private theorem Sampled.sum {ι : Type} {S : Finset ι} {d : ℕ} {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, Sampled d (F i)) : Sampled d (fun t => ∑ i ∈ S, F i t) := by
  have he : extract d 1 (fun t => ∑ i ∈ S, F i t) = ∑ i ∈ S, extract d 1 (F i) := by
    simp only [extract,smul_sum]
    rw [sum_comm]
  rw [Sampled,he]
  exact HasDerivAt.fun_sum h

private theorem sampled (d : ℕ) (h : n ≤ N) (f : Reverse.Test A n) (z : Word A N) :
    Sampled d (fun t => coefficient hc hp (mix g v t) d n N ⟨h⟩ f z) := by
  simp only [coefficient,extract,Finset.sum_apply,Pi.smul_apply]
  refine Sampled.sum fun j hj => Sampled.sum fun i _ => Sampled.scale ?_ _
  simp_rw [curve_mix,Prod.fst_add,Prod.smul_fst]
  let L : Module.End ℝ (Reverse.Test A N) →ₗ[ℝ] ℝ :=
    (LinearMap.proj z).comp (LinearMap.applyₗ (Reverse.lift h f))
  exact Potential.Variation.tangent ((Update.Power.response_form hc hp N j).map L)
    (mem_range_succ_iff.mp hj) _ _

def node (d : ℕ) : Rule A :=
  extract (d+1) 1 fun t => coefficient hc hp (mix g v t) (d+1)

theorem node_real (d : ℕ) (h : n ≤ N) (f : Reverse.Test A n) (z : Word A N) :
    coeff d (change hc hp g v h (fun w => C (f w)) z) = node hc hp g v d n N ⟨h⟩ f z := by
  have he := change_rate hc hp g v h (fun w => C (f w)) z (d+1)
  simp only [coeff_succ_X_mul,Potential.Posterior.real] at he
  have ht := he.unique (sampled hc hp g v (d+1) h f z)
  simpa only [node,extract,Finset.sum_apply,Pi.smul_apply] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
