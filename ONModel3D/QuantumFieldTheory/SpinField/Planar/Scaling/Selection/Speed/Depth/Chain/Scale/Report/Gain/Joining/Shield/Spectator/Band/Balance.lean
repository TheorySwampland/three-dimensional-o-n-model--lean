module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkNatural
import Mathlib.Tactic.FieldSimp

/-! Compare the two prices only within the actual interval used by the inverse program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region budget)
open Network.Volume (Space)
open Precision.Seed (Bare)
open scoped Classical Topology NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {u r K b t : ℝ}
    {X Y : Finset Site} {η θ a : Wide}
    {w : Flow.Family} {y : Space} {B : Kernel} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

variable (hb : Bulk.Size F u r b) (hE : MeasurableSet E) (e : Bulk.Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b η θ (x y))
    (hw : η.val < θ.val) (hK : 1 ≤ K)

theorem kernel_balance {a a' : Wide} (ha : η.val ≤ a.val) (ha' : η.val ≤ a'.val)
    (hta : a.val ≤ θ.val) (hta' : a'.val ≤ θ.val)
    (n : ℕ) (w : Fiber F u r X) (f g : Table.Map (Site × Fiber F u r X))
    (he : ∀ y, Slot.price F a.val y.2.val * f y = Slot.price F a'.val y.2.val * g y) :
    Slot.price F a.val w.val * N.eval _ ((bare hb hE e hs h hw hK X).run a n w) f =
      Slot.price F a'.val w.val * N.eval _ ((bare hb hE e hs h hw hK X).run a' n w) g := by
  rw [kernel_eval hb hE e hs h hw hK ha,kernel_eval hb hE e hs h hw hK ha',
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (Acceleration.Start.Local.region_measurable r X)] with y hy
  by_cases hd : (w.val,y) ∈ Bulk.domain F T ∩ E
  · have hx : insert (site r y) X ⊆ X :=
      Finset.insert_subset (show site r y ∈ X from hy) (Finset.Subset.refl _)
    have hh := (law_coeff e hs h n).agree w.property hd.1 ha ha' (.inr ⟨hta,hta'⟩) (Shell.test f (site r y))
      (Shell.test g (site r y)) (fun v hv => Shell.test_balance he _ v (hv.enlarge le_rfl hx))
    dsimp only [Bulk.weight,Bulk.placed]
    rw [indicator_of_mem hd,indicator_of_mem hd]
    have hp := Slot.price_pos F a.val w.val
    have hp' := Slot.price_pos F a'.val w.val
    dsimp only
    field_simp
    rw [mul_assoc (Bulk.mass ..),mul_assoc (Bulk.mass ..)]
    exact congrArg (Bulk.mass F T b w.val y * ·) hh
  simp only [Bulk.weight,indicator_of_notMem hd,zero_mul,mul_zero]

theorem bare_natural (X : Finset Site) :
    (bare hb hE e hs h hw hK X).Natural := by
  intro a b ha hab hb' i w
  apply N.ext
  intro f
  rw [Bare.reprice,N.eval_push,map_smul,_root_.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (Slot.price_pos F b.val w.val).ne'
  rw [← mul_assoc,Acceleration.Start.price_damp,sub_sub_cancel]
  apply kernel_balance hb hE e hs h hw hK (ha.trans hab) ha hb' (hab.trans hb')
  intro y
  rw [N.pull_apply,id_eq,← mul_assoc,Acceleration.Start.price_damp,sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
