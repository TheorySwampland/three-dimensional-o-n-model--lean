module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose a single real error and a single box cutoff for all template words, sites and radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Finset Filter WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C b₀ q δ χ : ℝ} {B : ℕ}
    {a : Arm.Rate} {u : Setting ν b D (A₀+1) (C+1) q a}
    {L j n k : ℕ} {M H c A E K Z σ : ℝ}

structure Fund (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Book κ)
    (D A₀ C b₀ : ℝ) (B : ℕ) where
  q : ℝ
  a : Arm.Rate
  u : Setting ν b D (A₀+1) (C+1) q a
  decay : (B:ℝ)^3*a.r < 1
  δ : ℝ
  slack : Relative.Slack κ u.M₀ A₀ C b₀ B q δ (Layout.precision u)
  c : ℝ
  positive : 0 < c
  cost : Relative.CutPrice c
  η : ℝ
  small : 0 < η
  inside : Replace.loss u.l u.H u.C D * η ≤ δ/2
  outside : Replace.loss u.l u.H (c*c) (max 1 (c*D)) * η ≤ δ/2

theorem fund (hν : IsFreeBoundaryState betaChi ν) (b : Book κ)
    (hD : 1 ≤ D) (hA : 0 ≤ A₀) (hC : 0 ≤ C) (hB : 1 < B) (hb : 3 < b₀) :
    Nonempty (Fund ν b D A₀ C b₀ B) := by
  obtain ⟨q,r,hq,hq',hr,hr',hh⟩ := rates hB hb
  obtain ⟨a,ha,⟨u⟩⟩ := setting (A₀ := A₀+1) hν b hD (add_nonneg hC zero_le_one) hq hr hr'
  obtain ⟨δ,hs⟩ := Relative.slack κ (Layout.precision_pos u)
    (zero_le_one.trans u.forward.1) hA hC hq'
  obtain ⟨c,hc,hc'⟩ := Relative.cut_price
  let I := Replace.loss u.l u.H u.C D
  let J := Replace.loss u.l u.H (c*c) (max 1 (c*D))
  let X := max 1 (max I J)
  have hx : 0 < X := zero_lt_one.trans_le (le_max_left ..)
  let η := δ/2/X
  have he := div_pos (half_pos hs.positive) hx
  have hx' : X*η = δ/2 := mul_div_cancel₀ _ hx.ne'
  refine ⟨q,a,u,by rwa [ha],δ,hs,c,hc,hc',η,he,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right ((le_max_left I J).trans (le_max_right 1 _)) he.le).trans_eq hx'
  exact (mul_le_mul_of_nonneg_right ((le_max_right I J).trans (le_max_right 1 _)) he.le).trans_eq hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
