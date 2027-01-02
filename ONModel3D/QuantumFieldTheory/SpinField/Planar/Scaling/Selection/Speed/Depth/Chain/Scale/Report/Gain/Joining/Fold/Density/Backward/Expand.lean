module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Node

/-! Extract only the prescribed jet degree from a varying test. This costs one posterior order, independently of its support. -/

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

theorem expand (d : ℕ) (h : n ≤ N) (f : Word A n → Direction) :
    (fun z => coeff d (change hc hp g v h f z)) =
      ∑ i ∈ range (d+1), node hc hp g v (d-i) n N ⟨h⟩ (fun w => coeff i (f w)) := by
  funext z
  have hs := change_rate hc hp g v h f z (d+1)
  rw [coeff_succ_X_mul] at hs
  apply hs.unique
  rw [Finset.sum_apply]
  let F (i : ℕ) (w : Word A n) := C (coeff i (f w))
  let P (t : ℝ) := projection hc hp (mix g v t) h
  have hv (t : ℝ) : coeff (d+1) (projection hc hp (mix g v t) h f z) =
      (∑ i ∈ range (d+1), coeff (d+1-i) (P t (F i) z)) + coeff 0 (P t (F (d+1)) z) := by
    have he := congrFun (Potential.Posterior.expand hc hp (mix g v t) h f (d+1)) z
    simpa only [Finset.sum_apply,sum_range_succ _ (d+1),Nat.sub_self,P,F,Potential.Posterior.real]
      using he
  have ht : HasDerivAt (fun t => ∑ i ∈ range (d+1), coeff (d+1-i) (P t (F i) z))
      (∑ i ∈ range (d+1), node hc hp g v (d-i) n N ⟨h⟩ (fun w => coeff i (f w)) z) 0 := by
    refine HasDerivAt.fun_sum fun i hi => ?_
    have hh := change_rate hc hp g v h (F i) z (d-i+1)
    rw [coeff_succ_X_mul] at hh
    rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi)),← node_real]
    exact hh
  have h₀ := change_rate hc hp g v h (F (d+1)) z 0
  rw [coeff_zero_X_mul] at h₀
  simp_rw [hv]
  simpa only [add_zero] using! ht.add h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
