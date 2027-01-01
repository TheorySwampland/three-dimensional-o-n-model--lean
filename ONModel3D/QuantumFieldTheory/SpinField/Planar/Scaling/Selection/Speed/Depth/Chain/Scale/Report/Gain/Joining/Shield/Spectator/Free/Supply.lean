module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Raise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Cost

/-! Build the high projection on its original kit and transfer both observation bounds before forgetting the auxiliary annular coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical NonGaussian Network Network.Flow Filter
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

open Shield.Spectator.Free (Prepared Estimate)
variable {ν : Collision.State} {hν : IsFreeBoundaryState betaChi ν} {S : LatticeFamily}
    {p₀ : RealTest} {H q : ℝ}

include s Y c hu hu' hη in
theorem build_prepared {a' : ℝ} (ha' : t.a ≤ a') (hD : 1 ≤ F.cost) (hH : 1 ≤ H) (hq : 0 ≤ q)
    (hm : t.a * q ≤ markPrice B)
    (he : Shield.Spectator.Free.Estimate hν S p₀ Q Δ k F.protect B F.cost H q) :
    ∃ X : Supply κ Q Δ p d u η, Nonempty (Transport z bound t X) ∧
      X.F.cost = a' * F.cost ∧ X.N = N ∧ Prepared hν S p₀ X := by
  have h₁ := t.one.trans ha'
  obtain ⟨K,hK,hR⟩ := (realization h₁ z).exists
  let F' := frame F h₁ hK
  let F₀ := frame F t.one hK
  have hs : F₀.cost ≤ F'.cost := mul_le_mul_of_nonneg_right ha' F.cost_pos.le
  have h : Room F' u η (B^3) :=
    ⟨hR.fit,hu',hu,hη,pow_pos F.ratio.property _,le_rfl⟩
  let c' := placement h₁ hK c
  obtain ⟨q₁,hq₁,hd,he₁⟩ := Y.range.right
  have hl₁ : B^p < t.a * B^3 := by
    rw [Y.radius]
    exact Real.rpow_lt_rpow_of_exponent_lt Y.large Y.range.left
  have hl₂ : t.a * B^3 < B^q₁ := by
    rw [Y.radius]
    exact Real.rpow_lt_rpow_of_exponent_lt Y.large hd
  obtain ⟨E,hE⟩ := restrict_inverse (show low Q Δ p ≤ low Q Δ P from band_mono Y.le)
    _ Y.bijective
  have hc := Y.control
  rw [← Y.radius] at hc
  have hp₀ := paid (F := F) (Q := Q) t.one hK Y.gain
  have hp := increase_paid F₀.cost_pos hs F.ratio.property hp₀
  let m := profile s h c' hR (one_pos.trans_le t.one) Y.large hq₁ (d := p) rfl he₁ hl₁ hl₂
    s.value_one hp hc E hE
  let o := High.sheet F.period hR.sound F'.cost_pos hp
  let X : Supply κ Q Δ p d u η := ⟨F',N,k,h,c',m,o,hR,Y.large,Y.radius,rfl,rfl,rfl,
    steady hR.sound F'.cost_pos hp F.period_gt s.value_one,rfl,rfl⟩
  have ho : o = increase F₀.cost_pos hs (raise t.one t.sheet) := by
    rw [base z.sound bound t Y.gain hK]
    exact (increase_sheet F.period z.sound F₀.cost_pos hs hp₀ hp).symm
  let move := (increaseTone F F₀.cost_pos hs).comp (tone F t.one)
  refine ⟨X,⟨⟨move,?_,?_,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl,?_⟩
  · change increaseTone F F₀.cost_pos hs (tone F t.one (F.slice t.sheet η.width)) =
      F.slice o η.width
    rw [ho,slice,increase_slice]
  · intro x
    change Flow.value F'.cost F.period_pos
      (F.put o η.width (increaseTone F F₀.cost_pos hs (tone F t.one x))) η.width = _
    rw [ho,increase_read,← t.down_put]
    exact response t.one hK t.sheet η.width x
  exact ⟨F.cost,H,q,hD,le_mul_of_one_le_left F.cost_pos.le h₁,hH,hq,hm,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
