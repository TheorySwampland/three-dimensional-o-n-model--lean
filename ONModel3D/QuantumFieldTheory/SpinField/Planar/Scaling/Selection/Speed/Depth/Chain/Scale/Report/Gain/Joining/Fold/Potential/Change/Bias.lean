module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Equivalent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean
import Mathlib.Tactic.Positivity

/-! Choose the canonical centered expansion of the transferred mark, preserving the actual rotation and the scalar explicitly. A scalar offset contributes only the expected block volume at order zero and disappears from every higher response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter MeasureTheory Reference UniqueCFT.Report
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays blockSum blockSum_apply canon canon_hasSum advance)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Actual.Update (Layers central vary)
open Actual.Update.Ring (rough rough_nonneg input input_le input_two vary_price Step)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {H U V : Layers A} {m N k d : ℕ} {δ D c C : ℝ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

section

open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zeroMean zeroMean_decays
  zeroMean_mean zeroMean_sum)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Physical (Centered Fixed)
variable {β : Group3 →* Equiv.Perm A}

def adjusted (hq : ∀ S x, 0 < entries q S x) (U : Layers A) : Layers A :=
  canon hq (summed q (zeroMean q U))

include hq in
theorem adjust_price (hδ : 0 < δ) (hk : 1 ≤ k) (hU : Decays q (2*k) δ D U) :
    Decays q (2*k) (δ/2) (Source.factor δ * (D+D)) (adjusted hq U) := by
  have h : Source.Bound q k δ (D+D) (summed q (zeroMean q U)) :=
    ⟨_,zeroMean_decays (by omega) hU,rfl⟩
  exact h.canonical hq hk hδ

include hq in
theorem adjust_sum (hδ : 0 < δ) (hU : Decays q 2 δ D U) :
    summed q (adjusted hq U) = summed q (zeroMean q U) := by
  exact (canon_hasSum hq _ (half_pos hδ) (by omega)
    (adjust_price (k := 1) hq hδ le_rfl hU)).tsum_eq

include hq in
theorem adjust_constant (hδ : 0 < δ) (hU : Decays q 2 δ D U) :
    ∃ a : ℝ, summed q U - summed q (adjusted hq U) = a • (Hilbert.tests q).one := by
  rw [adjust_sum hq hδ hU]
  exact zeroMean_sum (k := 1) hδ le_rfl hU

include hq in
theorem adjust_invariant (hs : Symmetric β q) (hK : Respects β K)
    (hδ : 0 < δ) (hU : Decays q 2 δ D U) (hi : Update.Invariant β U) :
    Update.Invariant β (adjusted hq U) ∧ Centered (summed q (adjusted hq U)) ∧
      Jet.canonical hq (summed q (adjusted hq U)) = adjusted hq U := by
  rw [adjust_sum hq hδ hU]
  have ht := zeroMean_decays (by decide : 0 < 2) hU
  exact ⟨(Fixed.layers hs hK le_rfl hδ ht (Jet.valid_center q hi).1).canonical hq,
    Centered.layers hq le_rfl hδ ht (fun _ => zeroMean_mean ..),rfl⟩

end

section

open Chain.Scale.Report.Gain.Carrier (advance_apply)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_decays)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem offset (q : Letters A) (U : Layers A) : Center.Offset (zeroMean q U) U :=
  ⟨fun r => -Chain.Scale.Report.Gain.Carrier.Spin.wordMean q r (U r),
    fun _ _ => sub_eq_add_neg _ _⟩

variable [Nonempty A]

include hq in
theorem advance_one (hh : Homogeneous q) (hp : K.push q = z) :
    advance hh hq hp (Hilbert.tests q).one =
      ((box m).card:ℝ) • (Hilbert.tests z).one := by
  rw [advance_apply,blockSum_apply]
  simp only [Meet.Restart.Layer.translate_one,sum_const,card_univ,Fintype.card_coe,
    map_nsmul,Meet.Reading.Reverse.constant,Nat.cast_smul_eq_nsmul]

include hq in
theorem advance_bias (hh : Homogeneous q) (hp : K.push q = z)
    (hδ : 0 < δ) (hU : Decays q 2 δ D U) :
    ∃ a : ℝ, advance hh hq hp (summed q U) - advance hh hq hp (summed q (adjusted hq U)) =
      a • (Hilbert.tests z).one := by
  obtain ⟨a,ha⟩ := adjust_constant hq hδ hU
  refine ⟨a*(box m).card,?_⟩
  rw [← map_sub,ha,map_smul,advance_one,smul_smul]

include hq hz in
theorem transfer_forward (hh : Homogeneous q) (hp : K.push q = z)
    (hδ : 0 < δ) (hD : 0 < D)
    (hH : Decays q (input (d+1) 2) δ D H)
    (hU : Decays q (input (d+1) 2) δ D (zeroMean q U))
    (ha : Decays q (input (d+1) 2) δ D (adjusted hq U))
    (hV : Decays q 2 δ D U) (hc' : 0 < c)
    (hu : Decays z 2 c C (increment hc hq (d+1) H (zeroMean q U)))
    (hv : Decays z 2 c C (increment hc hq (d+1) H (adjusted hq U))) :
    summed z (forward hc hq z (d+1) H U) =
    summed z (forward hc hq z (d+1) H (adjusted hq U)) := by
  rw [← (offset q U).push hc hq H d]
  exact centered hc hq hz hh hp hδ hD hH hU ha (adjust_sum hq hδ hV).symm hc' hu hv

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
