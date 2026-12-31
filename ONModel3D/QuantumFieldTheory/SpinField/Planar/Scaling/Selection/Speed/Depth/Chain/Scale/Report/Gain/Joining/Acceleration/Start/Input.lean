module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Estimate

/-! The single activated column is the full source derivative at the origin. This applies also to multi-site supports, where that derivative vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Recipe

variable {κ : Type} {F : Frame κ} {u r C : ℝ} {X : Finset Site}
  {R : Recipe V G (Support.Space F u r X)} {cut : ℕ → Submodule ℝ G}

theorem singleton (a : R.Register X.card cut) (hx : 1 < X.card) (v : V) :
    R.read 1 0 (R.seed 1 (fun _ => v)) = 0 :=
  a.read 1 0 _ hx _ (a.seed _ _)

def input (a : R.Register X.card cut) (b : R.Cost X.card C) (hx : X.Nonempty)
    (J : V →L[ℝ] Support.Space F u r X)
    (hj : ∀ v, R.read 1 0 (R.seed 1 (fun _ => v)) = J v) :
    Shell F u r X V J (2*(2*rate C)) where
  series := R.series
  order := fun _ hn => a.order hn
  zero := a.order (Finset.card_pos.mpr hx)
  first := fun v => (R.series_axis 1 v).trans (hj v)
  bound := by
    intro n
    rcases lt_or_ge n X.card with hn | hn
    · rw [a.order hn,norm_zero]
      have := rate_nonneg b.one
      positivity
    exact b.series_bound hn

end Recipe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
