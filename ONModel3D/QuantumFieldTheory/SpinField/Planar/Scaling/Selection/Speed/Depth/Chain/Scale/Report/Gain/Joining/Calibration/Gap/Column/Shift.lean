module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Translate

/-! Number the input sites for the two pieces of a menu reading.
The shifted template sites and the entire unmerged tail are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column

open Network Network.Flow Finset Function
open Slot (Room scale)
open Letter.Period.Magnetic
open Report (tile zone center site site_mem Step Active Mode)
open Packing (Grid)
open Recovery.Letter (Word)
open Acceleration.Menu (Fits picked)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u t γ σ Δ : ℝ}
    {η : Wide} {m M N a q w n j : ℕ} {p : Flow.Pattern}
    (S : Step F u Δ σ m A Θ) (s : Active m S.r) (k : Fin s.val.card)
    (hr : 0 ≤ S.r) (ht : t < 1/2) (hq : (width q:ℝ)/width m ≤ t-S.r)

local notation "I" => { i // i ∈ zone m t }

theorem inner : ‖Report.center (site s.val k)‖ ≤ S.r :=
  (mem_filter.mp (mem_powerset.mp s.property (site_mem s.val k))).2

def shifted (z : Grid q) : I :=
  ⟨Local.shift hr ht (inner S s k) hq z,mem_filter.mpr ⟨mem_univ _,
    (Local.inside hr ht (inner S s k) z.val z.property hq).2⟩⟩

theorem shifted_injective : Injective (shifted S s k hr ht hq) :=
  fun _ _ h => Local.shift_injective hr ht (inner S s k) hq (congrArg Subtype.val h)

theorem translate_shift (x : Word A m) (z : Grid q) :
    translate (site s.val k) q x z = x (shifted S s k hr ht hq z).val := by
  rw [translate,dite_eq_left (Local.inside hr ht (inner S s k) z.val z.property hq).1]
  rfl

variable (B : Bands F m M N u) (hu : 1/3 ≤ u) (he : S.r + (tile F m M).val*u ≤ u)
    (v : Fin s.val.card → Mode A)
local notation "Y" => fan S B hu he s v k

def carry (h : S.r ≤ t) (i : ↥((fan S B hu he s v k).future a)) := Physical.Block.lift S s h i.val

theorem carry_injective (h : S.r ≤ t) : Injective (carry S s k B hu he v (a := a) h) :=
  (Physical.Block.lift_injective S s h).comp Subtype.val_injective

theorem separate (h : S.r ≤ t) (ha : a ≤ M) (hy : Local.Tile F.ratio.val q a w)
    (i : ↥((fan S B hu he s v k).future a)) (z : Grid q) : carry S s k B hu he v h i ≠ shifted S s k hr ht hq z := by
  intro e
  exact Local.shift_ne hy hr ht (inner S s k) hq (y := site s.val i.val)
    ((fan S B hu he s v k).from_root ha i.property) z (congrArg Subtype.val e)

theorem tail_carry (h : S.r ≤ t) (ha : a ≤ M) (x : Word A m) :
    tail S.mark v k (fan S B hu he s v k).bin a x = ∏ i : ↥((fan S B hu he s v k).future a),
      Report.read S.mark (x (carry S s k B hu he v h i).val) (v i.val) := by
  have hn : a ≠ N := (ha.trans_lt B.terminal).ne
  have hf : remaining k (fan S B hu he s v k).bin a = (fan S B hu he s v k).future a := by
    ext i
    rw [remaining,mem_filter,Fan.future,mem_filter]
    simp only [mem_univ,true_and,hn,ne_eq,not_false_eq_true]
    rfl
  unfold tail
  rw [hf]
  exact (prod_coe_sort ((fan S B hu he s v k).future a) (fun i => Report.read S.mark (x (site s.val i)) (v i))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column
end
