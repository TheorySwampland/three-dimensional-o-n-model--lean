module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coarse-scale representatives of a fixed centered sector have
the same inverse growth as the full low space. A single projection
controls the transverse part and the near-parent readout. -/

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

def expense (K : ℝ) := max 1 (max (K+1) (max (‖a.pull‖ * (K+1)) (‖a.pull‖ * K * ‖a.push‖)))

structure Sector (n : ℕ) (v : W) (R : J ≃L[ℝ] J) (c M : ℝ) where
  scale : ∀ x, X.m.i (b.push (R x)) = (X.m.t^n) (X.m.i (b.push x))
  shape : Point 2 → J →L[ℝ] V
  price : ∀ z, ‖shape z‖ ≤ M
  near : ∀ z, ‖z‖ ≤ c → ‖1 - (a.read b X.m.Q).comp (shape z)‖ ≤ 1/2
  inverse : ‖R.symm.toContinuousLinearMap‖ ≤ (B^n)^3
  exact_on : ∀ z x, a.part (deliver X n v z) (a.insert b X.m.S x) = shape z (R x)
  high : ∀ z x, a.read b X.m.Q x = 0 →
    ‖a.part (deliver X n v z) x‖ ≤ M * (B^n)^(-d) * ‖x‖

  raw : Point 2 → J →L[ℝ] E
  raw_bound : ∀ z, ‖raw z‖ ≤ M
  raw_apply : ∀ z x, a.pull (raw z x) = shape z x
  raw_exact : ∀ z x, deliver X n v z (a.push (a.insert b X.m.S x)) = raw z (R x)
  raw_high : ∀ z x, X.m.Q x = 0 → ‖deliver X n v z x‖ ≤ M * (B^n)^(-d) * ‖x‖

theorem Panel.sector {v : Table.Map X.F.Tone} {L : low Q Δ p ≃L[ℝ] low Q Δ p} (h : Panel X n v L c K) (hk : 1 ≤ K) (hf : a.Fits b X.m.Q)
    (hb : ‖b.push‖ ≤ 1) (he : ‖b.pull‖ ≤ 1) (hl : b.Retained L)
    (h₁ : penalty X a b K n ≤ 1) (h₂ : ‖X.m.Q‖ * penalty X a b K n ≤ 1/4) :
    ∃ R : J ≃L[ℝ] J, Nonempty (Sector X a b n v R c (expense X a K)) := by
  have hB : 0 < B := X.F.ratio.property
  have hK := zero_lt_one.trans_le hk
  obtain ⟨R,hR,hr⟩ := Section.restrict hl hb he (by positivity) (fun x => h.back (b.push x))
  have hcost := penalty_bound X a b h hk hf hr
  let Y (z : Point 2) := (moved X n v L z).comp b.push +
    a.correction b X.m.S (deliver X n v z) R
  have he₀ : K+1 ≤ expense X a K := (le_max_left ..).trans (le_max_right ..)
  have he₁ : max (‖a.pull‖*(K+1)) (‖a.pull‖*K*‖a.push‖) ≤ expense X a K :=
    (le_max_right ..).trans (le_max_right ..)
  refine ⟨R,fun x => (congrArg X.m.i (hR x)).trans (h.scale _),fun z => a.output b X.m.S (deliver X n v z) (moved X n v L z) R,?_,?_,hr,?_,?_,Y,?_,fun _ _ => rfl,?_,?_⟩
  · intro z
    exact (a.output_bound b _ _ _ _ (h.norm z) hb ((hcost z).trans h₁)).trans
      ((le_max_left ..).trans he₁)

  · intro z hz
    exact a.output_close b _ _ _ _ _ hf hb he (h.near z hz)
      ((mul_le_mul_of_nonneg_left (hcost z) (norm_nonneg X.m.Q)).trans h₂)
  · intro z x
    apply a.response
    intro y
    rw [hR]
    exact h.place z (b.push y)
  · intro z x hx
    have ht := hf.decay (by positivity : 0 ≤ K * (B^n)^(-d)) (send_high X h z) hx
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hu : ‖a.pull‖ * K * ‖a.push‖ ≤ expense X a K := (le_max_right ..).trans he₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity))
    exact le_of_eq (by ring)
  · intro z
    exact (norm_add_le _ _).trans ((add_le_add
      (((moved X n v L z).opNorm_comp_le b.push).trans
        ((mul_le_of_le_one_right (norm_nonneg (moved X n v L z)) hb).trans (h.norm z)))
      ((hcost z).trans h₁)).trans he₀)
  · intro z x
    change _ = moved X n v L z (b.push (R x)) +
      deliver X n v z (a.loss b X.m.S (R.symm (R x)))
    rw [R.symm_apply_apply,hR,← h.place]
    change _ = deliver X n v z (X.m.S (b.push x)) +
      deliver X n v z (a.push (a.insert b X.m.S x) - X.m.S (b.push x))
    rw [map_sub]
    abel
  intro z x hx
  exact (send_high X h z x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans he₀) (by positivity))
    (norm_nonneg _))

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
