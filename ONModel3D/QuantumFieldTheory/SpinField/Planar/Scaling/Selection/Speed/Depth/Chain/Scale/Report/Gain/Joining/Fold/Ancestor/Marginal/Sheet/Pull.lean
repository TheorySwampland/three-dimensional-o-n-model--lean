module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Sheet.Statement
import Mathlib.Tactic.Positivity

/-! Lift the marginal comparison and all required inverse bounds without changing either moment or support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet

open Finset PowerSeries WordJet UniqueCFT.Report Reference
open WordJet.Refine (project)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open Meet.Reading (positive)
open Update (Layers)
open Update.Ring (Step)
open Correction (cost base reciprocal Reveals)
open scoped Classical

variable {A I : Type} {k m N r s : ℕ} {δ D E : ℝ}

def power (k r : ℕ) := max (2*(2*(2*(2*r)))) ((k+1)*(2*(2*(2*r))))

def demand (k r : ℕ) := max 2 ((k+1)*power k r)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) {H G : ℕ → Layers A}

theorem price (hh : Homogeneous q) (hd : 0 < δ) (hD : 0 < D) (hs : s ≤ N)
    {j : ℕ} (hj : 0 < j) (hle : j ≤ power k r)
    (hH : ∀ i < k, Decays q (demand k r) δ D (H i)) :
    BoundedJet (table q hq (box s)) k j (fee k N D) (Marginal.weight H s) :=
  expense hq hh hs hj hd hD fun i hi => (hH i hi).mono
    (max_le_max le_rfl (Nat.mul_le_mul_left _ hle)) le_rfl le_rfl

set_option maxHeartbeats 1200000 in
theorem pull (hh : Homogeneous q) (hh' : Homogeneous z) (ht : K.push q = z)
    (hd : 0 < δ) (hD : 0 < D) (hr : 0 < r) {d : Word A N → I}
    (hH : ∀ i < k, Decays q (demand k r) δ D (H i))
    (hG : ∀ i < k, Decays z (demand k r) δ D (G i))
    {L : Word A N → Direction} (hl : ∀ x y, d x = d y → L x = L y)
    (h₀ : ∀ x, constantCoeff (L x) = 1)
    (he : BoundedJet (table z hz (box N)) k (2*(2*r)) E
      (fun x => Marginal.weight G N x - Node.prediction hc hq H N x * L x)) :
    Ready hc hq hz H G d k r E (budget k (combine N m) D) := by
  let p := law hc hq N
  let W := Marginal.weight H (combine N m) ∘ Prod.fst (β := Word A N)
  let U := Marginal.weight G N
  have h₁ : ∀ g, p.mean (g ∘ Prod.fst) = (table q hq (box (combine N m))).mean g :=
    input_pull _ _
  have h₂ : ∀ g, p.mean (g ∘ Prod.snd) = (table z hz (box N)).mean g :=
    output_box hq hz (Meet.Terminal.support hc N) ht
  have hw (j : ℕ) (hj : 0 < j) (hj' : j ≤ power k r) :
      BoundedJet p k j (fee k (combine N m) D) W :=
    (bounded_pull h₁ hj k _).mpr (price hq hh hd hD le_rfl hj hj' hH)
  have hu (j : ℕ) (hj : 0 < j) (hj' : j ≤ power k r) :
      BoundedJet (table z hz (box N)) k j (fee k (combine N m) D) U :=
    price hz hh' hd hD (le_combine N m) hj hj' hG
  have hx : ∀ x, constantCoeff (W x) = 1 := fun x => weight_one H _ x.1
  have hy : ∀ x, constantCoeff ((U ∘ Prod.snd (α := Word A (combine N m))) x) = 1 :=
    fun x => weight_one G _ x.2
  have ha := within k (combine N m) hD
  have hb := invert k (combine N m) hD
  have hi := hw ((k+1)*(2*(2*(2*r)))) (by positivity) (le_max_right ..)
  have hle : (k+1)*(2*r) ≤ power k r :=
    (Nat.mul_le_mul_left _ (by omega : 2*r ≤ 2*(2*(2*r)))).trans (le_max_right ..)
  refine ⟨L,hl,h₀,⟨?_,(hw _ (by omega) (le_max_left ..)).mono ha,
    (Correction.project_inverse Prod.snd (by omega) hx hi).mono hb,
    (Correction.project_inverse (d ∘ Prod.snd) (by omega) hx hi).mono hb,
    (Correction.project_inverse (d ∘ Prod.snd) (by omega) hy
      ((bounded_pull h₂ (by positivity) k U).mpr (hu _ (by positivity) hle))).mono hb⟩,
    (hu _ (by omega) (by unfold power;omega)).mono ha,
    (hw _ (by omega) (by unfold power;omega)).mono ha,
    (Correction.project_inverse (d ∘ Prod.snd) (by omega) hx (hw _ (by positivity) hle)).mono hb⟩
  simp only [Function.comp_apply,prediction]
  exact (bounded_pull h₂ (by omega : 0 < 2*(2*r)) _ _).mpr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Sheet
end
