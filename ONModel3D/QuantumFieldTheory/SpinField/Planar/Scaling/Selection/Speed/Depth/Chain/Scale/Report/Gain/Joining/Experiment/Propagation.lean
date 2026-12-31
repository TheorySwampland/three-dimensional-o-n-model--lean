module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Unroll
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Deviation

/-! Track a perturbation along all descendants of an arbitrary physical cell.
The constants here are used with the restart depth held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

namespace Reading

def tip (m : ℕ) : (k : ℕ) → Site → (Fin k → ↥(box m)) → Site
  | 0,z,_ => z
  | k+1,z,p => tip m k (child m z (p 0)) (Fin.tail p)

def spread (m k : ℕ) (f g : Site → Law A) (z : Site) :=
  ∑ p : Fin k → ↥(box m), ∑ x, |(f (tip m k z p)).mass x - (g (tip m k z p)).mass x|

omit [Nonempty A] in
theorem spread_succ (m k : ℕ) (f g : Site → Law A) (z : Site) :
    spread m (k+1) f g z = ∑ d, spread m k f g (child m z d) := by
  unfold spread
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ↥(box m))).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,tip,Fin.cons_zero,Fin.tail_cons]

omit [Nonempty A] in
theorem push_gap (H : Word A m → Law A) (f g : Site → Law A) (k : ℕ) (z : Site) (x : A) :
    |((push (fun _ => H))^[k] f z).mass x - ((push (fun _ => H))^[k] g z).mass x| ≤
      (Fintype.card (Word A m):ℝ)^k * spread m k f g z := by
  induction k generalizing z x with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul,spread,tip,sum_const,card_univ,
      Fintype.card_fun,Fintype.card_fin,one_smul]
    exact single_le_sum (f := fun x => |(f z).mass x - (g z).mass x|)
      (fun _ _ => abs_nonneg _) (mem_univ x)
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',push,push,Law.bind_mass,
      Law.bind_mass,Law.mean,Law.mean,← sum_sub_distrib,spread_succ,pow_succ',mul_assoc]
    refine (abs_sum_le_sum_abs ..).trans ?_
    let M := (Fintype.card (Word A m):ℝ)^k *
      ∑ d, spread m k f g (child m z d)
    refine (sum_le_sum (g := fun _ => M) (fun w _ => ?_)).trans_eq ?_
    · rw [← sub_mul,abs_mul,abs_of_pos ((H w).positive _)]
      refine (mul_le_of_le_one_right (abs_nonneg _) ((H w).le_one _)).trans ?_
      unfold M
      rw [mul_sum]
      refine (telescope univ (f := fun d =>
        (((push (fun _ => H))^[k] f) (child m z d)).mass (w d))
        (g := fun d => (((push (fun _ => H))^[k] g) (child m z d)).mass (w d))
        (fun i => ?_) (fun i => ?_)).trans (sum_le_sum fun d _ => ih (child m z d) (w d))
      all_goals rw [abs_of_pos (Law.positive ..)]; exact Law.le_one _ _
    rw [sum_const,card_univ,nsmul_eq_mul]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
