module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Limit
import Mathlib.Tactic.Linarith

/-! Pass to the limit in the mixed insertion with one fixed
central test. The extensive terms depend only on the translation class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Actual.Update
open Actual.Update.Ring
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading.Orbit.Insertion (Degree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Filter NonGaussian
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η ρ c C : ℝ}
variable [Nonempty A] {z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {hz : ∀ S x, 0 < entries z S x}
open scoped Topology

theorem cutoff_limit (d : ℕ) : Tendsto (fun N => (Update.Ring.start d N:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*Update.Ring.span d)] with N h
  exact (Nat.le_div_iff_mul_le (span_pos d)).mpr h

omit [Nonempty A] in
theorem common {z : Letters A} {U W : Layers A} (hρ : 0 < ρ) (hc : 0 < c)
    (hu : Decays z 2 c C (Field.increment U))
    (hw : Decays z 2 c C (Field.increment W))
    (hz : ∀ S x, 0 < entries z S x)
    (he : ∀ᶠ N in atTop, Moment (table z hz (box N)) 2 (exp (-(ρ*N)))
      (fun x => U N x - W N x)) :
    summed z (Field.increment U) = summed z (Field.increment W) := by
  have h := ((Potential.Cell.tendsto hc hu).sub (Potential.Cell.tendsto hc hw)).norm
  have h₀ : Tendsto (fun N : ℕ => exp (-(ρ*N))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto h h₀ ?_
  filter_upwards [he] with N he
  rw [(Hilbert.tests z).expand_sub,Lp.norm_def,toReal_eLpNorm]
  exact (he.expand (by decide)).2

theorem mixed (h : Stable ν η) (hp : Potential.Screen ν η)
    (hs : Step ν hc q z η) (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
    (hδ : 0 < δ) (hD : 0 < D) {W : Layers A}
    (hV : Decays q (input d 2) δ D V) (hH : Decays q (input d 2) δ D H)
    (hW : Decays q (input d 2) δ D W)
    (hb : 0 < b) (hZ : Couple.Shifts hs.homogeneous (input d 2) b M (summed q V - summed q H)) :
    summed z (Potential.increment hc hq d V W) = summed z (Potential.increment hc hq d H W) := by
  obtain ⟨c,hc',C,_,ht⟩ := Potential.tail hp m d 2 (by decide) hδ hD
  have h₁ := ht hc hq hz hs hV hW
  have h₂ := ht hc hq hz hs hH hW
  let e := min δ (b/2)
  have he : 0 < e := lt_min hδ (half_pos hb)
  obtain ⟨ρ,hρ,hr⟩ := h m d 2 le_rfl e he D
  refine common hρ hc' h₁ h₂ hz ?_
  have ht' := Real.tendsto_exp_atTop.comp ((cutoff_limit d).const_mul_atTop he)
  filter_upwards [hr,ht'.eventually_ge_atTop M] with N hr hM
  exact (hr hc hq hz hs (hV.mono le_rfl (min_le_left ..) le_rfl)
    (hH.mono le_rfl (min_le_left ..) le_rfl)
    (hZ.mono le_rfl (by linarith only [show e ≤ b/2 from min_le_right ..]) hM)).1 W
      (hW.mono le_rfl (min_le_left ..) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
