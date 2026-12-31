module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Evaluate a complete block of translates on a single input word before the channel is sampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Terminal (rule)

variable {m : ℕ} {K : Channel (width m) A}

def bundle (m : ℕ) (hn : n ≤ r) (f : Word A n → ℝ) (x : Word (Word A m) r) : ℝ :=
  ∑ u : ↥(box m), f (crop (move_inside u.property
    ((Nat.add_le_add_left hn m).trans (child_room m r))) ((group A r m).symm x))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bundle_bound (m : ℕ) (hn : n ≤ r) {f : Word A n → ℝ} (hf : ∀ x, |f x| ≤ B)
    (x : Word (Word A m) r) : |bundle m hn f x| ≤ (box m).card*B := by
  unfold bundle
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => hf _).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem bundle_expand (hh : Homogeneous p) (m : ℕ) (hn : n ≤ r) (f : Word A n → ℝ) :
    (Hilbert.tests p).expand (box (combine r m)) (bundle m hn f ∘ group A r m) =
      blockSum hh m ((Hilbert.tests p).expand (box n) f) := by
  have he : bundle m hn f ∘ group A r m =
      ∑ u : ↥(box m), f ∘ crop (move_inside u.property
        ((Nat.add_le_add_left hn m).trans (child_room m r))) := by
    funext x
    simp only [bundle,Function.comp_apply,Equiv.symm_apply_apply,Finset.sum_apply]
  rw [he,← Meet.Correction.expand_apply,map_sum,blockSum_apply]
  exact sum_congr rfl fun u _ => by rw [Meet.Correction.expand_apply,expand_crop hh]

variable [Nonempty A]

theorem output_table (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (ht : K.push p = q) (r : ℕ) :
    (blockTable p hp m r).bind (batch (rule hc 0)) = table q hq (box r) :=
  block_output (r := Tier.Route.last (rule hc 0)) (hc := hc) rfl hp hq ht r

theorem bundle_prediction (hc : Meet.Mixing.Interior K)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (ht : K.push p = q) (hn : n ≤ r) (f : Word A n → ℝ) (y : Word A r) :
    reading hq r (Carrier.advance hh hp ht ((Hilbert.tests p).expand (box n) f)) y =
      ((blockTable p hp m r).posterior (batch (rule hc 0)) y).mean (bundle m hn f) := by
  rw [reading,advance_apply,← bundle_expand hh m hn]
  exact (Meet.Taylor.actual_report (Hilbert.sample p hp) ht (Meet.Terminal.support hc r) y
    (bundle m hn f ∘ group A r m)).symm.trans
      (block_posterior (r := Tier.Route.last (rule hc 0)) (hc := hc) rfl hp (bundle m hn f) y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
