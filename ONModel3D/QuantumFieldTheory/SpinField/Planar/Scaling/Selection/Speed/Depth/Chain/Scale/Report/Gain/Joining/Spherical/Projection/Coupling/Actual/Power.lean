module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Scale
import Mathlib.Tactic.Linarith

/-! Fix the block size before shrinking the stationary neighborhood. The same
size pays the high remainder and the two occupied traversals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open Network.Volume (unitVolume)
open Filter
open Registration
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ P d u : ℝ} [FiniteDimensional ℝ (low Q Δ 3)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η : Wide} {X : Supply κ Q Δ 3 d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)
    {I : Type} (f : Filter I) (L₀ : I → Kernel 2) (δ₀ : I → ℝ)

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 6144

open Chamber (Stride)
open Projection.Tower (Cost)
open Pressure.Grid.Actual (reserve)

variable {t J c f L₀ δ₀} (a : Window t J c f L₀ δ₀)
  {M : Model t.frame} {s : Spacing}
  (h : Registered t c a.μ a.C a.U a.K a.ε M s)

local notation "N" => ((3:ℕ)^(a.w*X.F.long))

theorem Window.powers (V : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      4 ≤ ((N^(m+1):ℕ):ℝ)^a.σ ∧ 1 < N^(m+1) ∧
      4*V*((N^(m+1):ℕ):ℝ)^(1-d) ≤ 1 := by
  have hN : 1 < N := (Precision.Seed.Bare.Rooted.odd_ratio a.period X.large).1
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hN).comp (tendsto_add_atTop_nat 1)
  have hσ := (tendsto_rpow_atTop a.rate.1).comp (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [hσ.eventually_ge_atTop 4,ht.eventually
    (Pressure.Hard.Control.eventually_large a.high V)] with m h₁ h₂
  exact ⟨h₁,one_lt_pow₀ hN (Nat.succ_ne_zero m),h₂⟩

include a in
theorem Window.nearby {b : ℕ} (hb : 1 < b) :
    ∀ᶠ i in f, (b:ℝ)^(δ₀ i-Δ) ≤ 2 := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hb)
  have ht := ((Real.continuous_const_rpow hb'.ne').tendsto _).comp (a.limit.sub_const Δ)
  rw [sub_self,Real.rpow_zero] at ht
  exact ht.eventually_le_const (by norm_num)

include h in
theorem Window.exterior :
    ∃ B : ℝ, ∀ (b : Grade.Raw t.gain t.book a.μ a.C (bound X) Δ)
      {Z : Type} (x : Z → Atlas.Space) (w : Finset Z),
      Pressure.Convolution.Raw.Priced b M x (1/M.radius) w B := by
  have hr : 1 ≤ M.radius := by linarith only [h.size,h.configured.size]
  exact h.priced _ (one_div_pos.mpr M.radius_pos) (one_div_le_one_div_of_le
    zero_lt_one hr |>.trans_eq (div_one _))
    (by rw [mul_div_cancel₀ _ M.radius_pos.ne'])

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
