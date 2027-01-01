module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation

/-! Advance the direction in the whole central block. The dual row is the first variation of the original signed update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Form Pair extract update)
open Actual.Update.Ring (Step)
open Actual.Reverse (Row)
open Meet.Reading (positive Hilbert)
open Meet.Green (discount discount_pos)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

abbrev Input (A : Type) (s : ℕ) := Pair A s × Pair A s

def direction (s d : ℕ) (w : Input A s) : Pair A s :=
  (forward hc hq z d w.1.1 w.2.1,
    extract (d+1) 1 fun t => (update hc hq hz s d (w.1 + t • w.2)).2)

open Actual.Update.Power (vary_form centralMap applyTo update_form weight center)

theorem mixed_form (s : ℕ) (N d : ℕ) :
    Form (d+1) (fun w : Input A s => mixed hc hq N d w.1.1 w.2.1) := by
  let p := LinearMap.fst ℝ (Layers A) (Row A s)
  let f := LinearMap.fst ℝ (Pair A s) (Pair A s)
  let g := LinearMap.snd ℝ (Pair A s) (Pair A s)
  exact ((vary_form hc hq N d).pre (p.comp f)).next
    ((centralMap A m N).comp (p.comp g)) (applyTo A m N)

theorem forward_form (z : Letters A) (s d : ℕ) :
    Form (d+1) (fun w : Input A s => forward hc hq z d w.1.1 w.2.1) := by
  have h : Form (d+1) (fun w : Input A s => fun N => mixed hc hq N d w.1.1 w.2.1) := by
    intro I _ v
    choose L hL using fun N => mixed_form hc hq s N d v
    refine ⟨fun w N => L N w,fun a => ?_⟩
    funext N
    refine (hL N a).trans ?_
    rw [Finset.sum_apply]
    rfl
  exact (h.map Actual.Update.Field.increment).map (center z)

theorem form_extract {I J : Type} [AddCommGroup I] [Module ℝ I] [AddCommGroup J] [Module ℝ J]
    (f : I → ℝ → J) (h : ∀ t, Form d (fun x => f x t)) (n k : ℕ) :
    Form d (fun x => extract n k (f x)) := by
  intro R _ v
  choose L hL using fun t => h t v
  refine ⟨fun w => extract n k (fun t => L t w),fun a => ?_⟩
  simp only [extract,hL,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => smul_comm _ _ _

theorem direction_form (s d : ℕ) :
    Form (d+1) (direction hc hq hz s d) := by
  refine (forward_form hc hq z s d).pair
    (form_extract (fun w : Input A s => fun t =>
      (update hc hq hz s d (w.1 + t • w.2)).2) ?_ (d+1) 1)
  intro t
  exact ((update_form hc hq hz s d).pre
    (LinearMap.fst ℝ (Pair A s) (Pair A s) + t • LinearMap.snd ℝ (Pair A s) (Pair A s))).map
    (LinearMap.snd ℝ (Layers A) (Row A s))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
