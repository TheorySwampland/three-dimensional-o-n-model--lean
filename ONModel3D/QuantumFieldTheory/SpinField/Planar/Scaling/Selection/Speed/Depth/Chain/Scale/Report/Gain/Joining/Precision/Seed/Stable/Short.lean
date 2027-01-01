module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Sensor

/-! Obtain the ordinary short-table branch before imposing any acceleration or growth estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open scoped Classical Topology

namespace Bare.Rooted.Stable

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η)
    {β M a n m j i ℓ : ℕ} {H δ C P D σ ε T : ℝ}

local notation "r" => Subtype.val (scale X₀.F ℓ)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Period.Magnetic
open Speed.Depth.Chain.Lookup.Symmetry

variable {c e t b₀ C₀ : ℝ}

open Critical
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Packet.Field.Radial (System)
open Reference (Reader)
open Gain.Ladder (tri width_tri)

variable {w N₀ : ℕ} {q : ℝ} {ρ : Group3 →* Equiv.Perm A}

variable (Z₀ : A × Tag.Bits → Mass X₀.F u)

def ShortBranch (R : Replacement X₀.F u Δ σ)
    (ρ : Group3 →* Equiv.Perm A) (Y : A × Tag.Bits → Mass X₀.F u)
    (θ : Wide) (t : ℝ) {m : ℕ} (K : Reference.Channel (width m) (A × Tag.Bits)) : Prop :=
  ∃ (Θ : Type) (_ : Fintype Θ) (S : Step X₀.F u Δ σ m (A × Tag.Bits) Θ),
    S.η = θ ∧ S.mark = Tag.mark ∧ S.r = t ∧ 1 < S.clearance ∧
    S.op = R ∧ S.weights.Realizes K S.mark S.r ∧
    ∃ U, S.Branch (Orbit.project (bits ρ)) Y U ∧
      Calibration.Stationary.Attracts S (Orbit.project (bits ρ)) Y U ∧
      Calibration.Stationary.Stable S (Orbit.project (bits ρ)) Y Z₀ U

theorem short_uniform {G : Initial.Layout X₀.F u q} {V : ℝ → Reader (A × Tag.Bits)}
    {R : Replacement X₀.F u Δ σ} (sp : Flow.Spectrum Q Δ)
    (hσ : 0 < σ) (hs : Δ+4*σ < 3/2) (hl : Placement.loss X₀.F θ.val ≤ σ)
    (he : 0 < e) (hc : e < c) (ht : 0 ≤ t) (htu : t < u) (hC₀ : 0 < C₀)
    (hZ₀ : R.scalar Tag.mark R.base Z₀ = c)
    (L : Reading.Sheet θ R G sp.system N₀) (Z : Reading.Start G θ R c e V)
    (ρ : Group3 →* Equiv.Perm A) :
    ∀ᶠ m : ℕ in atTop, (∃ l : ℤ, (width m:ℝ) = X₀.F.period^l) →
      ∀ K : Reference.Channel (width m) (A × Tag.Bits), Meet.Mixing.Interior K →
      Expansion K Tag.mark Δ C₀ t →
      let Γ := Letter.Packet.Sensor.step Δ K
      Interval.Estimate c e (fun y => Interval.Leg.coefficient sp.system (Γ (V y))) →
      (∀ y, |y-c| ≤ e → Interval.Leg.Cell (bits ρ) (Γ (V y))) →
      ShortBranch X₀ Z₀ R ρ Z.trial.base θ t K := by
  have hb : u ≤ 2 := X₀.h.upper.le.trans (by norm_num)
  obtain ⟨_,_,hh⟩ := Calibration.Stationary.stable_ready R θ Tag.mark Z.trial he hc
    (Orbit.project_norm (F := X₀.F) (u := u) (bits ρ)) X₀.h.fit.one
    (lt_of_le_of_lt ht htu) X₀.h.upper ht htu hb hC₀ sp.positive.le hσ hs hl Z₀ hZ₀
  filter_upwards [hh] with m hm hl' K hi hE Γ hx hv
  obtain ⟨Θ,inst,S,hη,hmark,hr,hb₀,ho,hk,h₁⟩ := hm hl' K hi hE
  have hk' : S.weights.Realizes K S.mark S.r := by rw [hmark,hr]; exact hk
  have hb' : 1 < S.clearance := by rw [hb₀]; norm_num
  have ha := Reading.estimate L Z S he ho hη hb'.le hmark hk' hx hv
  obtain ⟨U,hu,_,_,ha',hst⟩ := h₁ ha
  exact ⟨Θ,inst,S,hη,hmark,hr,hb',ho,hk',U,hu,ha',hst⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
