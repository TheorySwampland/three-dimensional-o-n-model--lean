module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Sector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The retained invariant subspace and its projected graph
coordinates are chosen at the reference point. All block
estimates hold on a real neighborhood of that point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band



variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    (a : Projection.Section (Mass X.F u) V) (b : Projection.Section (low Q Δ p) J)
    {n : ℕ} {K c : ℝ} {v : Table.Map X.F.Tone} {L : low Q Δ p ≃L[ℝ] low Q Δ p}

def Preserved : Prop :=
  ∀ y, ∃ x, X.m.i (b.push x) = X.m.t (X.m.i (b.push y))

omit [FiniteDimensional ℝ J] in
theorem invariant (h : Preserved X b)
    (hl : ∀ y, X.m.i (L y) = (X.m.t^n) (X.m.i y)) : b.Retained L := by
  have he (m : ℕ) (y : J) : ∃ x, X.m.i (b.push x) = (X.m.t^m) (X.m.i (b.push y)) := by
    induction m with
    | zero => exact ⟨y,by simp⟩
    | succ m ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨z,hz⟩ := h x
      exact ⟨z,by rw [pow_succ' X.m.t,mul_apply_eq_comp,← hx,hz]⟩
  intro y
  obtain ⟨x,hx⟩ := he n y
  rw [← hl] at hx
  rw [← X.m.injective hx,b.identity]

theorem sector (hp : p ≤ 3) (hd : 3 < d)
    (hf : a.Fits b X.m.Q) (hb : ‖b.push‖ ≤ 1) (he : ‖b.pull‖ ≤ 1)
    (hl : Preserved X b) :
    ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ v in 𝓝 X.base,
      ∃ R : J ≃L[ℝ] J, Nonempty (Sector X a b n v R c M) := by
  obtain ⟨c,hc,K,hk,h⟩ := supply X hp hd
  have ht := penalty_limit X a b K hd
  have ht' := ht.const_mul ‖X.m.Q‖
  rw [mul_zero] at ht'
  refine ⟨c,hc,expense X a K,le_max_left ..,?_⟩
  filter_upwards [h,ht.eventually_le_const one_pos,ht'.eventually_le_const
    (by norm_num : (0:ℝ) < 1/4)] with i hi h₁ h₂
  obtain ⟨L,hL⟩ := hi
  filter_upwards [hL] with v hv
  exact Panel.sector X a b hv hk hf hb he (invariant X b hl hv.scale) h₁ h₂

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
