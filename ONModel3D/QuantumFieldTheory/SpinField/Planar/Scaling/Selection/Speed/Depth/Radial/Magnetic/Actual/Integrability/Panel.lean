module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the two test estimates to the physical posterior
and the true endpoint laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Reverse (normAt normAt_mono normAt_lift lift)
open Actual.Update (Layers posterior vary)
open Actual.Update.Ring (input moment_iff input_le energy_price marginal read_fibre rough)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N k d n t l j s : ℕ} {δ D M a B : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)


def budget (m d N : ℕ) :=
  price d * (8*1*(1+(combine N m:ℝ))^3)^d

theorem rough_le (m d N : ℕ) : rough m d N 1 ≤ budget m d N :=
  mul_le_mul_of_nonneg_right (price_ge _) (by positivity)

theorem prepare (hh : Homogeneous q) (ht : K.push q = z)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (hf : Decays q (2^(exponent d t)*2) δ 1 H)
    {F : Word A (combine N m) → ℝ}
    (hF : Moment (table q hq (box (combine N m))) (2^(d+1)*2) M F)
    (hs : Moment (table q hq (box (combine N m))) 1 (a^(t+d+1)*M) F) :
    Moment (table z hz (box N)) 1 (a^t*(budget m d N*M))
      (vary hc hq N d (fun _ => H) F) := by
  let r := Route.last (Meet.Terminal.rule hc 0)
  obtain ⟨U,_,_,_,_,J,b,G,w⟩ := tracked r
  have hr : r.kernel = Meet.Terminal.rule hc 0 := rfl
  have hE := energy_price hq hh (Nat.le_mul_of_pos_left 2 (by positivity : 0 < 2^(exponent d t))) hδ one_pos hf
    (combine N m)
  have hi := w.image (blockTable q hq m N)
  rw [block_output hr hq hz ht] at hi
  rw [← hi.moment,budget,mul_right_comm (price d)]
  have hf' := (marginal hq J N).moment F |>.mpr hF
  have hs' := (marginal hq J N).moment F |>.mpr hs
  have he' := (marginal hq J N).moment (energy H (combine N m)) |>.mpr hE
  refine (small_response (n := d) (terminal (b ∘ Prod.snd)) ha ha'
    (by positivity) hf' hs' he').dom fun x => ?_
  exact le_of_eq (congrArg abs (read_fibre w hr hq H d F x).symm)

include hz in
theorem panel (hh : Homogeneous q) (ht : K.push q = z)
    (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ) (hk : 2 ≤ k)
    (hf : Decays q (2^(exponent d t)*2) δ 1 H)
    (h : n ≤ N) (f : Word A n → ℝ)
    (hF : normAt q (input d k) f ≤ M)
    (hs : normAt q 1 f ≤ a^(t+d+1)*M) :
    normAt z 1 (posterior hc hq N d H (lift h f)) ≤ a^t*(budget m d N*M) := by
  rw [← moment_iff hz one_pos]
  refine prepare hc hq hz hh ht ha ha' hδ hf (F := lift (le_combine N m) (lift h f)) ?_ ?_
  · rw [moment_iff hq (by positivity),normAt_lift,normAt_lift]
    exact (normAt_mono q ((Nat.mul_le_mul_left _ hk).trans (input_le d k)) f).trans hF
  rw [moment_iff hq one_pos,normAt_lift,normAt_lift]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
