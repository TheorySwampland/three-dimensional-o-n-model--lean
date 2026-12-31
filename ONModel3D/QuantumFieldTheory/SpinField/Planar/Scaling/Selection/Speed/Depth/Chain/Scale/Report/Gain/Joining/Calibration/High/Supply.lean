module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Measured
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A reference panel with a specified period, protection and spectral
gap. Keep the actual words, weighted sheet and realization with it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low Label realize)
open Mobius.Table (Outside Kit)
open Mobius.Table.Power.Annular (kit)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Flow.Joint.Change (exterior)
open Stress.Insertion.Radial (band_mono)

structure Supply (κ : Type) [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (Q : FieldLaw 2) (Δ p d u : ℝ) [FiniteDimensional ℝ (low Q Δ p)] (η : Wide) where
  F : Frame κ
  N : Tuning κ
  k : Kit κ
  h : Room F u η (F.ratio.val^3)
  c : Placement F u
  m : Panel h c (space Q Δ) (low Q Δ p)
  o : F.Tables
  valid : Realization F N (normalizedKernel Q) Δ k m.f m.g m.D
  large : 1 < F.ratio.val
  radius : m.a * F.ratio.val^3 = F.ratio.val^d
  dilation : m.t = radial (normalizedKernel Q) Δ F.ratio.val
  projection : m.π = (low Q Δ p).orthogonalProjectionOnto
  inclusion : m.i = (low Q Δ p).subtypeL
  stable : Steady F.cost F.period_pos o
    (weight m.a (Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val))
  row : m.r = exterior F h o (F.slice o η.width)
  ladder : m.v = table m.a o η (F.slice o η.width)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ a b A β P d p q u : ℝ} {η : Wide} {s : Spectrum Q Δ}
    [FiniteDimensional ℝ (low Q Δ P)] [FiniteDimensional ℝ (low Q Δ p)]
    {e : OrthonormalBasis κ ℝ (low Q Δ P)} {c : κ → Label a b →₀ ℝ}
    {y : κ → Outside →₀ ℝ} {j : ℕ}

theorem Candidate.supply (t : Candidate s e c y A (β^j) d)
    (hβ : 1 < β) (hj : j ≠ 0) (hb : b ≤ Mobius.Table.unit/2)
    (hr : p ≤ P) (hq : 0 ≤ q) (hg : p < d) (hd : d < q)
    (he : low Q Δ q = low Q Δ p)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hη : η.val ≤ 1/10) :
    ∃ X : Supply κ Q Δ p d u η, X.F.period = β ∧ X.F.long = j ∧ X.F.protect = A := by
  have hG : 4 * Real.exp 1 ≤ β^j := by
    have hA := pow_le_pow_left₀ (by norm_num) t.protect 2
    linarith only [Real.exp_one_lt_three,hA,t.ratio]
  obtain ⟨C,hC,hcost⟩ := t.budget.exists
  let z := configure Δ A c y hβ hj hC
  obtain ⟨l,hl⟩ := (realize_frames e c y hb s t.protect t.ratio hG hβ hj hC).exists
  obtain ⟨N,_,hs⟩ := (z.frame l 0 le_rfl).tuning
  obtain ⟨K,hK,hR⟩ := (hl N hs).exists
  let F := z.frame l K hK
  let B := β^j
  let a₀ := B^d/B^3
  have hB := t.large
  have hpos : 0 < B := one_pos.trans hB
  have ha : 0 < a₀ := by unfold a₀; positivity
  have hρ : a₀ * B^3 = B^d := div_mul_cancel₀ _ (by positivity)
  have h : Room F u η (B^3) := ⟨hR.fit,hu',hu,hη,by positivity,le_rfl⟩
  have pc := placement z hb hR.fit hu
  have hl₁ : B^p < a₀ * B^3 := by rw [hρ]; exact Real.rpow_lt_rpow_of_exponent_lt hB hg
  have hl₂ : a₀ * B^3 < B^q := by rw [hρ]; exact Real.rpow_lt_rpow_of_exponent_lt hB hd
  obtain ⟨E,hE⟩ := restrict_inverse (show low Q Δ p ≤ low Q Δ P from band_mono hr)
    _ t.bijective
  have hw := hcost hR.sound
  have hc := t.control
  erw [← hρ] at hc
  let m := profile s h pc hR ha hB hq (d := p) rfl he hl₁ hl₂ s.value_one hw hc E hE
  let o := sheet F.period hR.sound F.cost_pos hw
  let X : Supply κ Q Δ p d u η := ⟨F,N,kit e c y,h,pc,m,o,hR,hB,hρ,rfl,rfl,rfl,
    steady hR.sound F.cost_pos hw F.period_gt s.value_one,rfl,rfl⟩
  exact ⟨X,rfl,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
