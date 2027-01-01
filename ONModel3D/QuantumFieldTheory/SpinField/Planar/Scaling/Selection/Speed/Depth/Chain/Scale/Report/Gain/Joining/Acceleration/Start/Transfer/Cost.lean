module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Build

/-! Retain the actual cost per item and the tuning of the repriced template. These are used when its inner response is paired with an outer diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical Network Network.Flow Filter
open Slot (Room Placement)
open Network.Flow.Grade (Gain)
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit diagram)
open Diagram (Graph)
open Stress.Insertion.Radial (band_mono)

variable {Q : FieldLaw 2} {Δ p P d u : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] [FiniteDimensional ℝ (low Q Δ P)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {η : Wide} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ} (s : Spectrum Q Δ)
    (z : Realization F N (normalizedKernel Q) Δ k f g D)
    (bound : Diagram.Weight.Bound F.cost (fun ω : Graph F.protect F.ratio.val =>
      diagram (normalizedKernel Q) Δ k F.ratio.val ω.2.val))
    (t : Network.Flow.Grade.Gain F (baseline F.period z.sound F.cost_pos bound))

local notation "B" => F.ratio.val

variable (Y : Data z bound t p P d) (c : Placement F u)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hη : η.val ≤ 1/10)

include s Y c hu hu' hη in
theorem build_cost :
    ∃ X : Supply κ Q Δ p d u η, Nonempty (Transport z bound t X) ∧
      X.F.cost = t.a * F.cost ∧ X.N = N := by
  obtain ⟨K,hK,hR⟩ := (realization t.one z).exists
  let F' := frame F t.one hK
  have h : Room F' u η (B^3) :=
    ⟨hR.fit,hu',hu,hη,pow_pos F.ratio.property _,le_rfl⟩
  let c' := placement t.one hK c
  obtain ⟨q,hq,hd,he⟩ := Y.range.right
  have hl₁ : B^p < t.a * B^3 := by
    rw [Y.radius]
    exact Real.rpow_lt_rpow_of_exponent_lt Y.large Y.range.left
  have hl₂ : t.a * B^3 < B^q := by
    rw [Y.radius]
    exact Real.rpow_lt_rpow_of_exponent_lt Y.large hd
  obtain ⟨E,hE⟩ := restrict_inverse (show low Q Δ p ≤ low Q Δ P from band_mono Y.le)
    _ Y.bijective
  have hc := Y.control
  rw [← Y.radius] at hc
  have hp := paid (F := F) (Q := Q) t.one hK Y.gain
  let m := profile s h c' hR (one_pos.trans_le t.one) Y.large hq (d := p) rfl he hl₁ hl₂
    s.value_one hp hc E hE
  let o := High.sheet F.period hR.sound F'.cost_pos hp
  let X : Supply κ Q Δ p d u η := ⟨F',N,k,h,c',m,o,hR,Y.large,Y.radius,rfl,rfl,rfl,
    steady hR.sound F'.cost_pos hp F.period_gt s.value_one,rfl,rfl⟩
  have ho : o = raise t.one t.sheet := (base z.sound bound t Y.gain hK).symm
  refine ⟨X,⟨⟨tone F t.one,?_,?_,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
  · change tone F t.one (F.slice t.sheet η.width) = F.slice o η.width
    rw [ho,slice]
  intro x
  change value F'.cost F'.period_pos (F'.put o η.width (tone F t.one x)) η.width = _
  rw [ho,← t.down_put]
  exact response t.one hK t.sheet η.width x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
