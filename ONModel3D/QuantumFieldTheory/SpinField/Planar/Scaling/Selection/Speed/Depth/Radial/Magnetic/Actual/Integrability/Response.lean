module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Last
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local small-test estimate is uniform in the field and
row amplitudes, with the precise degree of homogeneity. -/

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


open Update.Dual (reading reading_apply)
open Update.Ring (span span_pos Step Physical)
open Reverse (mass mass_nonneg)
open Real (exp)
open MeasureTheory

variable {F : Reverse.Row A s} {c : ℝ} {R : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

theorem reading_price (h : Physical ν η) (m n k d t l : ℕ) (hk : 2 ≤ k) (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {q z : Letters A} {K : Channel (width m) A}
      (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {s : ℕ} {H : Layers A} {F : Reverse.Row A s} {B D : ℝ},
      Step ν hc q z η → 0 < B → 0 ≤ D →
      Decays q (field_order n k t l) δ B H → Fine z k d (t+1) l D F →
      Fine q (input n k) (d+3*n) t (l+n+2) (C*D*B^n) (reading hc hq n H F) := by
  obtain ⟨c,hc',_,_,R,hr⟩ := Update.Dual.result h m n k d (by omega) hδ one_pos
  have hn := transfer_nonneg m n d t R c
  refine ⟨transfer m n d t R c+1,by positivity,?_⟩
  intro A _ _ _ _ q z K hc hq hz s H F B D step hB hD hH hF
  let U := B⁻¹ • H
  have hu : Decays q (field_order n k t l) δ 1 U := by
    simpa only [abs_of_pos (inv_pos.mpr hB),inv_mul_cancel₀ hB.ne'] using hH.scale B⁻¹
  have he := (hr hc hq hz step (hu.mono (le_max_left _ _) le_rfl le_rfl)
    (hF.priced (by omega)) hD).2
  have hw := reading_unit hc hq hz step.homogeneous step.push hk hδ hu hF hD hc' he
  rw [show H = B • U from (smul_inv_smul₀ hB.ne' H).symm,Update.Clip.reading_scale]
  have hs := hw.scale (B^n)
  rw [abs_of_pos (pow_pos hB n)] at hs
  refine hs.mono (by positivity) le_rfl le_rfl le_rfl ?_
  rw [add_mul,one_mul,add_mul]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
