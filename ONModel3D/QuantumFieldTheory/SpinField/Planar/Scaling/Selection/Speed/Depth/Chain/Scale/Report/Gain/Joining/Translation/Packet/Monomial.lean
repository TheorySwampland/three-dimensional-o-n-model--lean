module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.EnvelopeOrder

/-! The observed test and each of its two sets of microscopic insertions depend only on their occupied sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {T T' : Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

def rows (T : Tilt A) (W : Finset Site) (x : Site → A) : ℂ → ℂ :=
  ∏ i ∈ W, row T i (x i)

def monomial (T : Tilt A) (F : Test A) (W V : Finset Site) (x : Site → A) (z : ℂ) :=
  (F x:ℂ) * (rows T W x * rows T V x) z

omit [Fintype A] [Nonempty A] in
theorem local_rows (T : Tilt A) (hw : W ⊆ L) : DependsOn (rows T W) (L : Set Site) := by
  intro x y he
  exact prod_congr rfl fun i hi => congrArg (row T i) (he i (hw hi))

omit [Fintype A] [Nonempty A] in
theorem local_monomial (T : Tilt A) (hf : Reads M F) (hm : M ⊆ L) (hw : W ⊆ L) (hv : V ⊆ L) :
    DependsOn (monomial T F W V) (L : Set Site) := by
  intro x y he
  funext z
  rw [monomial,monomial,(hf.support.mono (coe_subset.mpr hm)) he,
    local_rows T hw he,local_rows T hv he]

omit [Fintype A] in
theorem rows_complete (T : Tilt A) (W : Finset Site) (x : ↥T.zone → A) (z : ℂ) :
    rows T W (Translation.complete T.zone x) z = Attach.choice T z W x := by
  have he : T.zone.restrict (Translation.complete T.zone x) = x := by
    funext i
    change Translation.complete T.zone x i.val = x i
    rw [Translation.complete,dite_eq_left i.property]
  rw [rows,Finset.prod_apply,Attach.choice,Finset.prod_apply]
  exact prod_congr rfl fun i _ => by rw [← row_eq,he]

variable [MeasurableSingletonClass A]

theorem raw_scan (T : Tilt A) (hf : Reads T.zone F) (W : Finset Site)
    (D : Finset (Finset Site)) (hw : W ⊆ T.zone) (hd : support D ⊆ T.zone) :
    (fun z => rawMarked T F W z D) = scan T.base (monomial T F W (support D)) := by
  rw [scan_eq T.base (local_monomial T hf Subset.rfl hw hd)]
  funext z
  rw [Finset.sum_apply]
  change (∑ x : ↥T.zone → A, (entries T.base T.zone x:ℂ) *
    (((F (Translation.complete T.zone x):ℂ) * Attach.choice T z W x) *
      Attach.choice T z (support D) x)) = _
  refine sum_congr rfl fun x _ => ?_
  dsimp only [monomial,Pi.mul_apply]
  rw [rows_complete,rows_complete,mul_assoc (F _ : ℂ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
