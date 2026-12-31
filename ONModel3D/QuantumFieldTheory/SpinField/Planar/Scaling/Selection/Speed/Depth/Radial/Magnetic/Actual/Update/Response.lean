module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Step

/-! Identify the two linear terms of the finite posterior with the
reverse prediction and the energy charge used by the interior solver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update

open Finset Reference Meet.Reading
open Meet.Taylor (table kernel)
open Meet.Coefficient (backward identity feedback reverse reverse_apply mean_apply)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (table_bind mean_lift)
open Chain.Scale.Report.Gain.Carrier (energy)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s k : ℕ} {K : Channel (width m) A} {q q' : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ U x, 0 < entries q U x)
    (hq' : ∀ U x, 0 < entries q' U x)

def response (s k : ℕ) (H : Fin k → Layers A) : Module.End ℝ (Reverse.Test A s) :=
  (vary hc hq s k H).toLinearMap.comp (Reverse.lift (le_combine s m))

def average (s : ℕ) : Reverse.Row A s :=
  (Meet.Coefficient.mean (table q hq (box s))).toLinearMap

theorem average_apply (s : ℕ) (f : Reverse.Test A s) :
    average hq s f = (table q hq (box s)).mean f := mean_apply _ _

theorem response_apply (s k : ℕ) (H : Layers A) (f : Reverse.Test A s) :
    response hc hq s k (fun _ => H) f = posterior hc hq s k H f := rfl

theorem response_unit (s k : ℕ) (H : Fin (k+1) → Layers A) :
    response hc hq s (k+1) H 1 = 0 :=
  Meet.Coefficient.cancel _ _ _ _

theorem response_base (h : K.push q = q') (s : ℕ) (H : Layers A) :
    (average hq' s).comp (response hc hq s 0 (fun _ => H)) = average hq s := by
  subst q'
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply,response_apply,posterior_zero,average_apply,average_apply,
    ← table_bind hq hq' (Meet.Terminal.support hc s)]
  exact ((table q hq (box (combine s m))).posterior_average
    (kernel (Meet.Terminal.support hc s)) (fun x => f (extract (le_combine s m) x))).trans
      (mean_lift hq (Critical.Cut.box_subset (le_combine s m)) f)

theorem response_first (h : K.push q = q') (s : ℕ) (H : Layers A) (f : Reverse.Test A s) :
    average hq' s (posterior hc hq s 1 H f) =
      Chain.Scale.Report.Gain.Interior.pairing hc hq s f (energy H (combine s m)) := by
  subst q'
  let P := table q hq (box (combine s m))
  let R := kernel (Meet.Terminal.support hc s)
  let L := energy H (combine s m)
  let X := fun x => f (extract (le_combine s m) x)
  rw [average_apply,← table_bind hq hq' (Meet.Terminal.support hc s)]
  change (P.bind R).mean (backward P R 1 (fun _ => L) X) =
    reverse P R 1 (Fin.snoc 0 L) (Meet.Coefficient.mean (P.bind R)) X
  have he : (Fin.snoc (α := fun _ : Fin 1 => Word A (combine s m) → ℝ) 0 L) = fun _ => L := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  rw [he,reverse_apply,mean_apply]

variable {κ : ℝ} {z : ℕ → Letters A} (hκ : 0 < κ) (hz : ∀ j, Lower (z j) κ)

theorem response_charge (s j : ℕ) (h : K.push (z j) = z (j+1)) (V : ℕ → Layers A) :
    (average (positive (hz (j+1)) hκ) s).comp
      (response hc (positive (hz j) hκ) s 1 (fun _ => V j)) =
      Interior.charge hc hκ hz s V j := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply,response_apply,response_first hc (positive (hz j) hκ)
    (positive (hz (j+1)) hκ) h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update
end
