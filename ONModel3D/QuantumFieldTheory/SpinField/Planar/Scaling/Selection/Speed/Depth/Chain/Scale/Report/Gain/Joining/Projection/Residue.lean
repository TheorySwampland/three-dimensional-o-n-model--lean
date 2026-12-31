module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Ready

/-! An independent uniform translation on the experimental box
has the prescribed law of predecessors on every translated subbox.
Consequently, the signed private contribution is exactly the local
history score in coordinates centered at its own site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Finset Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Trial (Joint)
open Draw (Tape Cell)
open Real (exp log)
open scoped Classical

open History (Stage Disclosure origin)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band.Tree (combine)
open Tile (Sample record experiment format joint θ Residue)

variable {A B U : Type} {m R R' n : ℕ} {i : Cell R}
    [Fintype U]

theorem residue_shift (j R : ℕ) (hn : n ≤ 8*R) (v : Site) (f : Finset Site → ℝ) :
    (θ j R).mean (fun t => f (Phase.before j (box n) 0 (Phase.lift t + v))) =
      (Phase.schedule j).mean (box n) 0 f := by
  have h := Phase.reads j (show (0 : Site) ∈ box (8*R) from (origin _).property)
    (fun S => f (S ∩ box n))
  simp only [Phase.before_inter j (Critical.Cut.box_subset hn)] at h
  let N := Phase.period j (Phase.depth (box (8*R)))
  let g (z : Site) := f (Phase.before j (box n) 0 z)
  refine Eq.trans (b := Phase.mean N (fun z => g (z+v))) ?_
    ((Phase.mean_shift h v).trans (Phase.agree h (Phase.reads j (show (0 : Site) ∈ box n from (origin n).property) f)))
  change (∑ t : Residue j R, (Fintype.card (Residue j R) : ℝ)⁻¹ * g (Phase.lift t + v)) =
    (∑ t : Residue j R, g (Phase.lift t + v)) / Fintype.card (Residue j R)
  rw [← mul_sum,div_eq_mul_inv,mul_comm]

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A}

variable (h : combine (8*R) m ≤ 8*R') (hp : ∀ S x, 0 < entries p S x)
    (K : Word A m → Law U) (b : U → B) (l : List (Stage (Word A m × U)))
    (F : ∀ k, Word A k → ℝ) (j L L' : ℕ)

local notation "J₀" => joint h hp K b (θ j R) l (Tile.phase j R l.length) F j L L'
local notation "T₀" => format h l b K (Tile.phase j R l.length)

def charge (hp : ∀ S x, 0 < entries p S x)
    (K : Word A m → Law U) (l : List (Stage (Word A m × U))) (j n : ℕ) :=
  History.score (Phase.schedule j) l (blockTable p hp m n) K (origin n)

theorem local_average (hh : Homogeneous p) (hd : Disclosure (b ∘ Prod.snd) l)
    (hn : n ≤ 8*R) (hw : Trace.window n i.val ⊆ box (8*R))
    (x : Sample A U (8*R') (8*R)) :
    (θ j R).mean (fun t => (T₀).fee J₀ j n t i x) =
      charge hp K l j n (crop hw (record h x).1) := by
  have hv : Image (J₀).Q (tape (blockTable p hp m n) K) (view T₀ hw) :=
    (Tile.both h hp K).comp (history_crop hp hh hw K)
  have ht : Phased T₀ (J₀).θ j (Phase.schedule j) n i :=
    fun _ f => residue_shift j R hn i.val f
  refine (fee_average (W := T₀) (J := J₀) (l := l) hd rfl hw hv ht x).trans ?_
  have he : crop hw (record h x).1 (origin n) = (record h x).1 i :=
    congrArg (record h x).1 (center hw)
  unfold charge History.score
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
