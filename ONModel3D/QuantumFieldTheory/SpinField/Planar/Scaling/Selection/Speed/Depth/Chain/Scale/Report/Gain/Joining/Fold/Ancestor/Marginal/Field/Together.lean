module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
/-! Compare the localized sum with the same finite potential panel. The free additive scalar is independent of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

open Recovery.Layer.Band.Tree (combine)
open Feedback (summed)
open Tier (lo)
open Real (exp)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k s : ℕ} {K : Channel (width m) A} {p z : Letters A} {δ D : ℝ}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hz : ∀ S x, 0 < entries z S x)

open Meet.Taylor (table)
open Tier (zeroMean)
open Update.Field (increment)

theorem panel [Nonempty A] (hh : Homogeneous p) (ht : K.push p = z)
    {C c : ℝ} (hk : 2 ≤ k) (hδ : 0 < δ) (hc' : 0 < c)
    {V : Hilbert p} (hV : Decays p k δ D (canon hp V))
    {G : Layers A} (hG : Decays z (2*k) c C (increment G)) :
    ∃ b : ℝ, ∀ s, Moment (table z hz (box s)) k
      (((box m).card*D+C)*exp (-(min δ c*s)))
      (fun x => partialWord (canon hz (advance hh hp ht V +
        summed z (zeroMean z (increment G)))) s x -
        (Update.potential hc hp s 0 (canon hp V) + G s) x - b) := by
  obtain ⟨b,hb⟩ := global_error hz hk hc' hG
  refine ⟨b,fun s => ?_⟩
  have h := (linear_error hc hp hz hh ht hk hδ hV s).add (hb s) (by omega)
  have hB (a : ℝ) (ha : 0 < a) (ht : min δ c ≤ a) :
      exp (-(a * ↑(s+1:ℕ))) ≤ exp (-(min δ c*s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul ht (Nat.cast_le.mpr (Nat.le_succ s))
      (Nat.cast_nonneg _) ha.le))
  have hD := hV.nonneg
  have hC := hG.nonneg
  refine NormLE.word ?_ (by omega) hz
  let W := advance hh hp ht V + summed z (zeroMean z (increment G))
  let L := Update.potential hc hp s 0 (canon hp V)
  rw [show (fun x => partialWord (canon hz W) s x - (L + G s) x - b) =
      partialWord (canon hz W) s - (L + (fun x => G s x + b)) by
        funext x
        simp only [Pi.sub_apply,Pi.add_apply]
        abel]
  rw [← (Hilbert.tests z).expand_sub (box s) (partialWord (canon hz W) s) (L + (fun x => G s x + b)),
    partial_expand,canon_sum,show (L + (fun x => G s x + b)) = (fun x => L x + (G s x + b)) from rfl,
    ← Contact.expand_add z (box s) L (fun x => G s x + b)]
  unfold W L
  rw [map_add,add_sub_add_comm]
  refine h.mono ?_
  rw [add_mul,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hB δ hδ (min_le_left ..)) (by positivity))
    (mul_le_mul_of_nonneg_left (hB c hc' (min_le_right ..)) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
