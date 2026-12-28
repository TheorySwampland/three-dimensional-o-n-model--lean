module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Order

/-! Line extraction on the graph without its field. The fixed point
for the physical jumps retains the terminal stay and hence gives the
ordinary source for one line and half of the pair source for two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open scoped ENNReal
open StatisticalMechanics.Susceptibility.Average
open Transfer (Reading)
open Trail (Radius Weight cut line stop lift paths paths_cut paths_eq)
open Filter
open scoped Topology


variable {I E : Type} [DecidableEq I] [Fintype I] [Fintype E] (G : Bridge.Graph I E)

def bare : Weight I := cut ⟨vacuum G,continuous_vacuum G⟩

omit [DecidableEq I] in
theorem bare_apply (q : Radius I) : bare G q = vacuum G q.val := rfl

omit [DecidableEq I] in
theorem bare_pos (q : Radius I) : 0 < bare G q := vacuum_pos _ _

private theorem read_line (b : I) (F : Reading I) (A : I → Reading I)
    (h : ∀ (q : Radius I) (a : I), A a q.val =
      (if a = b then ∫ t in (0:ℝ)..q.val a, F (Function.update q.val a t) else 0) +
        ∑ j, G.jump a j * ∫ t in (0:ℝ)..q.val a, A j (Function.update q.val a t)) (x : I) :
    line G x b (cut F) = cut (A x) := by
  have he : paths G (stop b (cut F)) = fun a => cut (A a) := by
    rw [paths_eq]
    funext a
    rw [Pi.add_apply,Trail.stop_apply,Trail.step_apply]
    simp only [Trail.hold_cut]
    ext q
    by_cases ha : a = b <;>
      simp only [ha,ite_true,ite_false,ContinuousMap.add_apply,ContinuousMap.smul_apply,
        ContinuousMap.sum_apply,ContinuousMap.zero_apply,smul_eq_mul,Trail.cut_apply,
        Transfer.hold_apply] <;> simpa only [ha,ite_true,ite_false] using h q a
  exact congrFun he x

theorem line_bare (x i : I) :
    line G x i (bare G) = cut ⟨fun q => source G q x i,continuous_source G x i⟩ :=
  read_line G i _ (fun a => ⟨fun q => source G q a i,continuous_source G a i⟩)
    (fun q a => source_step G _ q.property.1 a i) x

theorem line_bare_apply (q : Radius I) (x i : I) :
    line G x i (bare G) q = bare G q * response G q.val x i := by
  rw [line_bare,bare_apply,Trail.cut_apply]
  exact source_eq G _ _ _

theorem paired_bare (q : Radius I) (x z i : I) :
    line G x i (line G z i (bare G)) q = bare G q * (pairResponse G q.val x z i / 2) := by
  let A (a : I) : Reading I :=
    ⟨fun r => pairSource G r a z i / 2,(continuous_pairSource G a z i).div_const 2⟩
  rw [line_bare,read_line G i _ A (fun r a => pairSource_step G _ r.property.1 a z i),
    Trail.cut_apply,bare_apply,pairResponse]
  change pairSource G q.val x z i / 2 = _
  have hp := vacuum_pos G q.val
  field_simp

/-- Order is needed only on the interval below the initial radii. -/
theorem line_mono {q : Radius I} {F H : Weight I}
    (h : ∀ r : Radius I, r.val ≤ q.val → F r ≤ H r) (x i : I) :
    line G x i F q ≤ line G x i H q := by
  let A (K : Weight I) := Transfer.put i (Transfer.hold i (lift K))
  have ht (K : Weight I) :
      Tendsto (fun n => Transfer.paths G n (A K) x q.val) atTop (𝓝 (line G x i K q)) := by
    have he : (fun y => cut (A K y)) = stop i K := by
      funext y
      rw [Trail.stop_apply]
      unfold A
      rw [Transfer.put_apply]
      split
      · subst y
        rfl
      · exact map_zero _
    have hs := paths_cut G (A K) x
    rw [he] at hs
    exact (continuous_eval_const q).continuousAt.tendsto.comp hs
  refine le_of_tendsto_of_tendsto' (ht F) (ht H) fun n => ?_
  refine Transfer.paths_mono G n q.property.1 (fun y r hr hr' => ?_) x
  unfold A
  rw [Transfer.put_apply,Transfer.put_apply]
  split
  · refine Transfer.hold_mono i hr fun s hs hs' => ?_
    have hu := hs'.trans (hr'.trans q.property.2)
    rw [Trail.lift_apply F hs hu,Trail.lift_apply H hs hu]
    exact h _ (hs'.trans hr')
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
end
