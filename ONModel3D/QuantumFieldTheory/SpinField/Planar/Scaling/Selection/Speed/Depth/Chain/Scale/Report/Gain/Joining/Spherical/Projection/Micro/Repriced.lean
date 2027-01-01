module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Size

/-! For each admissible new cost and width the selected section has
a compatible microscopic copy, with the same sign decomposition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Atlas.Column Calibration.High
open Network.Eliminate (low)
open Filter Finset
open scoped Topology Classical
open Mark (negative)
open Mark.Orbit (push)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {t : Kit X.F u Δ η}

local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

variable {s : ℝ} (c : Selected X t) (hp : 0 ≤ X.F.protect) (hs : s ≤ 1)
    (a : Spacing) (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = X.F.period^l)

theorem repriced_signed (C : ℝ) (θ : Wide) (hC : 0 < C) (hl : Placement.loss X.F θ.val ≤ t.σ) :
    ∃ y : ℝ → U →L[ℝ] E, AnalyticAt ℝ y Δ ∧ ∀ᶠ δ in 𝓝 Δ,
      (∀ z, Paired η hp hs a ha ht C θ.val δ (c.injection δ z) (y δ z)) ∧
      ∀ spin : U →L[ℝ] U, (∀ w : E, X.m.Q (push negative w) = spin (X.m.Q w)) →
        ∀ x, push negative (y δ x) = y δ (spin x) := by
  obtain ⟨K,_,hk⟩ := small_size X.h.fit.one X.h.upper hs ha ht
  exact paired c hp hs a ha ht C θ hC hl hk

theorem repriced (C : ℝ) (θ : Wide) (hC : 0 < C) (hl : Placement.loss X.F θ.val ≤ t.σ) :
    ∃ y : ℝ → U →L[ℝ] E, AnalyticAt ℝ y Δ ∧ ∀ᶠ δ in 𝓝 Δ,
      ∀ z, Paired η hp hs a ha ht C θ.val δ (c.injection δ z) (y δ z) := by
  obtain ⟨y,hy,he⟩ := repriced_signed c hp hs a ha ht C θ hC hl
  exact ⟨y,hy,he.mono fun _ h => h.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
