module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Mass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The response to the smooth probe is uniformly controlled in
both positions. Before integration its ordinary part has a single
integrable envelope independent of the probe position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Insertion (loss regularPart)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

def probeCost (z q : Point 2) :=
  density 3 q * (halfCost (chord 0 q) + halfCost (chord z q))

def tested (K : Kernel) (m : Point 2 → ℝ) (ε h : ℝ) (p z : Point 2) :=
  probe h p z * m z + ∫ q, regularPart ε (probe h p) z (K z) q

theorem probeCost_integrable (z : Point 2) : Integrable (probeCost z) :=
  Cap.integrable_area.mp
    (halfCost_integrable.add (Cap.integrable_centered (f := halfCost) halfCost_integrable z))

theorem probeCost_total (z : Point 2) : (∫ q, probeCost z q) = ∫ q, probeCost 0 q := by
  have he (w : Point 2) : (∫ q, probeCost w q) =
      2 * ∫ q, halfCost (chord 0 q) ∂Cap.area := by
    unfold probeCost
    rw [← Cap.integral_area, integral_add halfCost_integrable
      (Cap.integrable_centered (f := halfCost) halfCost_integrable w), Cap.centered w halfCost,
      two_mul]
  rw [he, he]

variable {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C n h : ℝ} {p z q : Point 2}

theorem ProbeBound.oscillation (B : ProbeBound n h) (hp : Cap.window n p ≠ 0)
    (h₀ : q ≠ 0) (hz : q ≠ z) :
    Cap.oscillation z (probe h p) q ≤ B.B * (halfCost (chord 0 q) + halfCost (chord z q)) := by
  have he := B.difference p hp q 0
  rw [B.fixed p hp, sub_zero] at he
  rw [Cap.oscillation, mul_add, ← singular_root (Cap.chord_positive h₀.symm),
    ← singular_root (Cap.chord_positive hz.symm), mul_left_comm B.B,
    mul_left_comm B.B (Cap.singular (chord z q))]
  exact add_le_add (mul_le_mul_of_nonneg_left he (Cap.singular_nonneg _ _))
    (mul_le_mul_of_nonneg_left (B.difference p hp q z) (Cap.singular_nonneg _ _))

theorem Representation.probe_bound (r : Representation F d T ε C K m)
    (B : ProbeBound n h) (z : Point 2) :
    ∀ᵐ q ∂volume, ∀ p, Cap.window n p ≠ 0 →
      |regularPart ε (probe h p) z (K z) q| ≤
        density 3 z * C * loss ε * B.B * probeCost z q := by
  filter_upwards [r.residual_ae z, volume.ae_ne 0, volume.ae_ne z] with q hq h₀ hz p hp
  have hc := mul_nonneg (mul_nonneg (mul_nonneg (density_pos 3 z).le r.cost)
    (density_pos 3 q).le) (zero_le_one.trans (Insertion.loss_one r.positive))
  exact ((hq _).trans (mul_le_mul_of_nonneg_left (B.oscillation hp h₀ hz) hc)).trans_eq
    (by unfold probeCost; ring)

theorem Representation.tested_price (r : Representation F d T ε C K m)
    (B : ProbeBound n h) :
    ∃ L ≥ 0, ∀ p, Cap.window n p ≠ 0 → ∀ z, |tested K m ε h p z| ≤ density 3 z * L := by
  let L := B.B * C + C * loss ε * B.B * (∫ q, probeCost 0 q)
  refine ⟨max L 0, le_max_right .., fun p hp z => ?_⟩
  have hb : |∫ q, regularPart ε (probe h p) z (K z) q| ≤
      density 3 z * C * loss ε * B.B * (∫ q, probeCost 0 q) := by
    rw [← probeCost_total z, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((probeCost_integrable z).const_mul _) ?_
    filter_upwards [r.probe_bound B z] with q hq
    rw [Real.norm_eq_abs]
    exact hq p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left L 0) (density_pos _ _).le)
  unfold tested
  have hm : |probe h p z * m z| ≤ B.B * (density 3 z * C) := by
    rw [abs_mul]
    exact mul_le_mul (B.bounded p z) (r.mass z) (abs_nonneg _) B.nonnegative
  exact ((abs_add_le _ _).trans (add_le_add hm hb)).trans_eq (by unfold L; ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
