module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Widen

/-! Identify every stationary entry of a single unraised response, uniformly after widening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter Mark
open Letter.Stationary (Generates)
open Letter.Period.Magnetic.Print (scaled canonical)
open Speed.Depth.Radial.Magnetic.Word.Layer (load inverse_widen)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Topology Classical

variable {κ σ : Type} [Fintype κ] [Fintype σ] {r : ℕ} {F : Frame κ}
    {Z : Fin r → MvPowerSeries (Fin r) ℝ} {η : Wide}
    {g : σ → (Fin r → ℝ) → ℝ}
    {L : Mark.Space (MvPowerSeries (Fin r) ℝ) →ₗ[MvPowerSeries (Fin r) ℝ] (MvPowerSeries (Fin r) ℝ)}
    {U : (Fin r → ℝ) → Mark.Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → (MvPowerSeries (Fin r) ℝ))}
    {Y : Family → (MvPowerSeries (Fin r) ℝ)}
    {b : Book κ} {x : (Fin r → ℝ) → Table.Map F.Tone}

set_option maxHeartbeats 1800000 in
theorem Physical.widened (h : Physical Z L U) (hu : IsUnit (matrixAt F U 0))
    (hd : ∀ y, gram F L (D y) = y) (hp : b.Printed L D F Y)
    (hi : Generates (fun i => complexSeries (Fin r) (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hx : AnalyticAt ℝ x 0)
    (hm : ∀ t, complexSeries _ (scaled F Y η.val t) - scalar (fun z => x z t) ∈
      forceIdeal (fun i => complexSeries (Fin r) (Z i))) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → ∀ β ≥ η.val, ∀ t,
      F.widen η.val β (x z) t = (Speed.Depth.Radial.Magnetic.Word.Layer.load F β t)⁻¹ *
        Letter.Period.Magnetic.Print.canonical b F (U z) (dualAt F U z) t.val.val := by
  let k := fun t : F.Tone => fun z => (Speed.Depth.Radial.Magnetic.Word.Layer.load F η.val t)⁻¹ *
    Letter.Period.Magnetic.Print.canonical b F (U z) (dualAt F U z) t.val.val
  have hy (i : F.Tone) : Realizes Z (scaled F Y η.val i) (fun z => x z i) :=
    ⟨((Table.eval i).analyticAt _).comp hx, hm i⟩
  have hy' (i : F.Tone) : Realizes Z (scaled F Y η.val i) (k i) := by
    rw [scaled,show Y i.val.val = _ from hp _ i.val.property.1 i.property]
    exact (Realizes.constant _ _).mul (h.canonical b hu hd _)
  have ha : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (fun y => x y i) z ∧
      AnalyticAt ℝ (k i) z := by
    filter_upwards [hx.eventually_analyticAt,h.common b hu] with z hx' hc i
    exact ⟨((Table.eval i).analyticAt _).comp hx',analyticAt_const.mul (hc i.val.val)⟩
  filter_upwards [identity hi hg hz (x := fun i z => x z i) hy hy' ha] with z h' h₁ β hβ t
  refine (Table.relax_apply_of_le F.size F.size_nonneg F.measurable_tone hβ (x z) t).trans ?_
  rw [show x z t = k t z from h' h₁ t]
  dsimp only [k]
  rw [← mul_assoc,inverse_widen]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
