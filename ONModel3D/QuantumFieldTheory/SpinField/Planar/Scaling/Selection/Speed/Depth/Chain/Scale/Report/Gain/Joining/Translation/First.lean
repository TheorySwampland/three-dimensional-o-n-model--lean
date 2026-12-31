module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Slice

/-! After a first attachment, the remaining average contains all unchosen weights still outside the selected neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

open Reference Reflect.Readout

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (T : Translation.Tilt A) (t : ℂ) (f : Test A)

def experiment (V : Finset Site) := observe T t f (choice T t V)

omit [MeasurableSingletonClass A] in
theorem open_sheet {V S : Finset Site} (hd : Disjoint V S) :
    total S (fun _ => t) (fun W => experiment T t f (V ∪ W)) =
      observe T t f (choice T t V * sheet T t S) := by
  rw [total,observe,spread,mul_sum,mul_sum,map_sum,sum_div]
  refine sum_congr rfl fun W hw => ?_
  have he : Disjoint V W := hd.mono_right (mem_powerset.mp hw)
  have hh : choice T t (V ∪ W) = choice T t V * choice T t W := prod_union he
  rw [experiment,observe,hh,mul_smul_comm,mul_smul_comm,map_smul,smul_eq_mul,mul_div_assoc]

theorem original (hf : Reads T.zone f) :
    T.mean ∅ f t = total T.zone (fun _ => t) (experiment T t f) := by
  rw [observe_eq T t hf]
  simpa only [empty_union,choice,prod_empty,one_mul] using
    (open_sheet T t f (V := ∅) (S := T.zone) (disjoint_empty_left _)).symm

def remote (G : Mesh Site) (P V : Finset Site) :=
  free (G.neighbors T.zone (fun i => {i})) (G.hits T.zone (fun i => {i}) P) T.zone V

omit [MeasurableSingletonClass A] in
theorem first (G : Mesh Site) (P V : Finset Site) :
    rest G T.zone (fun i => {i}) P (fun _ => t) (experiment T t f) V =
      observe T t f (choice T t V * sheet T t (remote T G P V)) := by
  have hd : Disjoint V (remote T G P V) := by
    unfold remote
    exact free_disjoint Subset.rfl
  refine Eq.trans ?_ (open_sheet T t f hd)
  unfold rest
  apply congrArg (total (remote T G P V) (fun _ => t))
  funext W
  apply congrArg (experiment T t f)
  ext
  simp only [mem_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
