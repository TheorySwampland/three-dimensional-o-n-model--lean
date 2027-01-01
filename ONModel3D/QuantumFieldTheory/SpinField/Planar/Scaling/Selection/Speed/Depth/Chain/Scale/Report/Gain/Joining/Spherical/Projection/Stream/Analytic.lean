module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Stream.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local

/-! Analytic dependence of the finite response to supplementary
readings. Its radius is allowed to depend on the fixed horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Network.Flow.Slot Calibration.High
open BoundedContinuousFunction
open scoped Ring

namespace Stream

section

variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem feed_analytic (A : ℕ → E →L[ℝ] E) (F : V →L[ℝ] E)
    {D : Y → V →L[ℝ] V} {r : Y → E →L[ℝ] V} {x : Y}
    (hD : AnalyticAt ℝ D x) (hr : AnalyticAt ℝ r x) (n : ℕ) :
    AnalyticAt ℝ (fun y => feed A F (D y) (r y) n) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [feed]; exact analyticAt_const
    | succ n =>
      simp only [feed]
      exact Finset.analyticAt_fun_sum _ fun j _ =>
        analytic_comp analyticAt_const (analytic_comp analyticAt_const (analytic_comp hD
          (analyticAt_const.add (analytic_comp hr (ih (n-j) (by omega))))))

end

open Critical
open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "τ" => (X.m.a*X.F.ratio.val^3)

set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def arc (n : ℕ) (v : W) : Line V →L[ℝ] E :=
  ((τ)⁻¹)^n • feed (fun j => X.m.a • X.h.advance j) (X.c.column η)
    (X.gram v)⁻¹ʳ (exterior X.F X.h X.o v) n

theorem arc_base (n : ℕ) : arc X n X.base = correction X.m n := by
  rw [arc,X.gram_base,← X.m.control.inverse,Supply.base,← X.row]
  rfl

theorem analytic (n : ℕ) : AnalyticAt ℝ (arc X n) X.base := by
  have ht : IsUnit (X.gram X.base) := X.gram_base.symm ▸ X.m.control.unit
  obtain ⟨v,hv⟩ := ht
  have hi : AnalyticAt ℝ Ring.inverse (X.gram X.base) := hv ▸ analyticAt_inverse v
  exact (analyticAt_const (v := ((τ)⁻¹)^n)).smul
    (feed_analytic (fun i => X.m.a • X.h.advance i) (X.c.column η)
      (hi.comp X.gram_analytic) (exterior_analytic X.F X.h X.o _) n)

theorem close (n : ℕ) : ∀ᶠ v in 𝓝 X.base,
    ‖arc X n v - correction X.m n‖ ≤ ((τ)⁻¹)^n := by
  have hp := mul_pos X.m.positive X.h.radius
  have ht : Tendsto (fun v => ‖arc X n v - correction X.m n‖) (𝓝 X.base) (𝓝 0) := by
    simpa only [arc_base,sub_self,norm_zero] using
      ((analytic X n).continuousAt.tendsto.sub_const (correction X.m n)).norm
  exact ht.eventually_le_const (pow_pos (inv_pos.mpr hp) n)

end Stream


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
