module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Common
import Mathlib.Tactic.Abel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Carry

/-! Transport the measured column using the same recentered one-step map and its full right derivative at the next visit. Remove both common-depth cutoffs only after this multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open Meet.Weight (actual start)
open Real (exp)
open scoped Topology Ring

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

open Secant

def successor (v : Family ℕ X X) : Family (ℕ × ℕ) X X :=
  fun z => v z.1

def carried (v : Family ℕ X X) (P : Family (ℕ × ℕ) X (Flow.Column X (ι → ℝ))) :=
  Move.transfer P (successor v) ⋄ (Series.identity (ℕ × ℕ) X X + derivative (successor v))

theorem transport (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hK : RefinedField l w J K)
    {k : ℕ} (hk : k ≠ 0) {v : Family ℕ X X} (hv : BoundedCoeff l v)
    (n N b : ℕ)
    (hm : ∀ᶠ D in atTop, OnWindow l w k n N b (fun s x i =>
      depthRow w K D 0 0 0 (s,i) n (fun _ => x) -
      carried v (depthRow w K D 1 1 1) (s,i) n (fun _ => x))) :
    OnWindow l w k n N b (shiftError (rawColumn w J K) v n) := by
  have ht : Tendsto Prod.fst (selected l w b) l := selected_first
  have hv' : BoundedCoeff (selected l w b) (successor v) :=
    fun i => (hv i).comp_tendsto ht
  have hb := (eventually_all_finset (range (n+1))).mpr
    (fun i _ => compare_row hw hJ hn hK b i N 1 1 1 le_rfl)
  obtain ⟨D,hD,he,hp⟩ := (hm.and (hb.and (compare_row hw hJ hn hK b n N 0 0 0 (by decide)))).exists
  have hc := carry_difference (P := depthRow w K D 1 1 1) (Q := actualRow w J K 1 1)
    (n := n) hv' (a := fun z => w z.1 ^ N)
    (fun i hi => he i (mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine add_cost hk ?_ (hp.neg_left.add hc) hD
  intro s i x
  rw [shiftError,_root_.add_apply,_root_.neg_apply,_root_.sub_apply,_root_.sub_apply]
  change actualRow w J K 0 0 (s,i) n (fun _ => x) -
    carried v (actualRow w J K 1 1) (s,i) n (fun _ => x) =
    -(depthRow w K D 0 0 0 (s,i) n (fun _ => x) - actualRow w J K 0 0 (s,i) n (fun _ => x)) +
    (carried v (depthRow w K D 1 1 1) (s,i) n (fun _ => x) -
      carried v (actualRow w J K 1 1) (s,i) n (fun _ => x)) + _
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
