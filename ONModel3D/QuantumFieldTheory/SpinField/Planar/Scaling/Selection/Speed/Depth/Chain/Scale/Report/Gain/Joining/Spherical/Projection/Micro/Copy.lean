module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Motion

/-! Compose the analytic reserved section with microscopic transport.
All signs and scalar tests use the same moving family. -/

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

variable (C : ℝ) (θ : Wide) (hC : 0 < C) (hl : Placement.loss X.F θ.val ≤ t.σ)

include hC hl in
theorem paired {K : ℝ}
    (hk : ∀ (w : Local X.F u) (hw : Plain w.val),
      Slot.size X.F (small hp w hs a ha ht hw).val ≤ Slot.size X.F w.val + w.val.1 * K) :
    ∃ y : ℝ → U →L[ℝ] E, AnalyticAt ℝ y Δ ∧ ∀ᶠ δ in 𝓝 Δ,
      (∀ z, Paired η hp hs a ha ht C θ.val δ (c.injection δ z) (y δ z)) ∧
      ∀ spin : U →L[ℝ] U, (∀ w : E, X.m.Q (push negative w) = spin (X.m.Q w)) →
        ∀ x, push negative (y δ x) = y δ (spin x) := by
  let D : Spacing := ⟨headroom (s/a.val) Δ C K θ.val,mul_pos (Real.exp_pos _) hC⟩
  obtain ⟨Y,hY,hy⟩ := motion hp hs a ha ht C θ D (Δ := Δ) (K := K) hC rfl hk
  refine ⟨fun δ => (Y δ).comp (source c D θ hl δ),?_,?_⟩
  · have hz : AnalyticAt ℝ (show ℝ → U →L[ℝ] E from source c D θ hl) Δ :=
      analytic_source c D θ hl
    exact Slot.analytic_comp hY hz
  filter_upwards [Metric.ball_mem_nhds Δ t.pos,Metric.ball_mem_nhds Δ one_pos] with δ hδ hd
  have hz : |δ-Δ| ≤ t.σ := by simpa only [Real.dist_eq] using (Metric.mem_ball.mp hδ).le
  have hu : |δ-Δ| < 1 := by simpa only [Real.dist_eq] using Metric.mem_ball.mp hd
  obtain ⟨hm,hn⟩ := hy δ hu
  refine ⟨fun z => hm η _ _ (matches_source c D θ hl hz z),?_⟩
  intro spin h x
  exact (hn (source c D θ hl δ x)).trans (congrArg (Y δ)
    (signed_source c D θ hl hz spin h x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
