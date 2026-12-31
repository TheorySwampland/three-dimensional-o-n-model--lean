module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Control
import Mathlib.Tactic.Positivity

/-! Coarse estimates on an individual panel. We use these only up to
the first radius where the exponential comparison takes over. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table)
open Reverse (normAt normAt_mono normAt_lift lift)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N k d n : ℕ} {δ D M : ℝ} {H : Layers A}
    {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

theorem input_le (d k : ℕ) : 2^(d+1)*k ≤ input d k := by
  rw [input,fibre_order]
  exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left k (by positivity : 0 < 2^d))).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem input_two (d : ℕ) (hk : 0 < k) : 2 ≤ 2^(d+1)*k := by
  rw [pow_succ,mul_comm (2^d),mul_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

def rough (m d N : ℕ) (D : ℝ) :=
  Fibre.price d * (8*D*(1+(combine N m:ℝ))^3)^d

theorem rough_nonneg (m d N : ℕ) (hD : 0 < D) : 0 ≤ rough m d N D :=
  mul_nonneg (Fibre.price_nonneg d) (by positivity)

theorem vary_price (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) (hf : Decays q (input d k) δ D H)
    {F : Word A (combine N m) → ℝ}
    (hF : Moment (table q hq (box (combine N m))) (2^(d+1)*k) M F) :
    Moment (table z hz (box N)) k (rough m d N D*M) (vary hc hq N d (fun _ => H) F) := by
  let r := Route.last (Meet.Terminal.rule hc 0)
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  have hr : r.kernel = Meet.Terminal.rule hc 0 := rfl
  have hE := energy_price hq hh (input_two d hk) hδ hD (hf.mono (input_le d k) le_rfl le_rfl)
    (combine N m)
  have hi := t.image (blockTable q hq m N)
  rw [block_output hr hq hz ht] at hi
  rw [← hi.moment,rough,mul_right_comm]
  have hf' := (marginal hq J N).moment F |>.mpr hF
  have he' := (marginal hq J N).moment (energy H (combine N m)) |>.mpr hE
  refine (Fibre.moment (n := d) (terminal (b ∘ Prod.snd)) hk hf' he').dom fun x => ?_
  exact le_of_eq (congrArg abs (read_fibre t hr hq H d F x).symm)

include hz
theorem posterior_price (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) (hf : Decays q (input d k) δ D H)
    (h : n ≤ N) (f : Word A n → ℝ) :
    normAt z k (posterior hc hq N d H (lift h f)) ≤ rough m d N D*normAt q (input d k) f := by
  rw [← moment_iff hz hk]
  have hk' : 0 < 2^(d+1)*k := by positivity
  refine vary_price hc hq hz hh ht hk hδ hD hf
    (F := lift (le_combine N m) (lift h f)) ((moment_iff hq hk' _).mpr ?_)
  rw [normAt_lift,normAt_lift]
  exact normAt_mono q (input_le _ _) _

theorem potential_price (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) (hf : Decays q (input d k) δ D H) (N : ℕ) :
    normAt z k (potential hc hq N d H) ≤ rough m d N D*((box m).card*(((N+1:ℕ):ℝ)*D)) := by
  rw [← moment_iff hz hk]
  have hF := central_price hq hh (by positivity : 0 < 2^(d+1)*k) hδ
    (hf.mono (input_le d k) le_rfl le_rfl) m N
  refine (vary_price hc hq hz hh ht hk hδ hD hf hF).dom fun x => ?_
  simp only [potential,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((d:ℝ)+1)⁻¹)]
  exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by simp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring
end
