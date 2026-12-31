module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Shorten
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The scalar counterterm has the limiting coefficient at a
fixed large logarithmic radius up to an error vanishing with the
hole. The bare spin can use a second, smaller hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift)

def tracking (F : Frame) (a r : ℝ) (p : Site) (g w : Point 2 → ℝ) :=
  F.correction (exp (-r)) p w / a * g (F.position p)

theorem leg_eq (F : Frame) (a r : ℝ) (p : Site) (g w : Point 2 → ℝ) :
    leg F a (exp (-r)) p g w =
      shield F (Reference.scalar F a) none p (exp (-r)) g -
        tracking F a r p g w • F.point (F.position p) := by
  rw [leg, Frame.insert_mask, smul_sub, smul_smul, ← Frame.mask_smul, tracking,
    div_eq_inv_mul, mul_assoc]
  rfl

theorem leg_error (F : Frame) (a : ℝ) (p : Site) (g w : Point 2 → ℝ)
    (φ : ℝ → ℝ) (v t : ℝ) (q : ℝ × ℝ) :
    let c := coefficientValue φ q.1 v t
    leg F a (exp (-q.1)) p g w - model F a p g φ v t q =
      (c - tracking F a q.1 p g w) • F.point (F.position p) -
        c • (F.point (F.position p) - F.mask (exp (-q.2)) p g (shift p F.bare)) := by
  intro c
  rw [leg_eq, model, corrected, sub_smul, smul_sub]
  change _ - (_ - c • F.mask (exp (-q.2)) p g (shift p F.bare)) = _
  abel

variable {F : ℕ → Frame} {a : ℕ → ℝ} {p : ℕ → Site}
    {u : Ultrafilter ℕ} {g w : ℕ → Point 2 → ℝ} {φ : ℝ → ℝ} {v t : ℝ}

theorem tracking_close (hc : Reference.Calibration u F a φ)
    (hg : Tendsto (fun i => g i ((F i).position (p i))) u (𝓝 v))
    (hw : Tendsto (fun i => w i ((F i).position (p i))) u (𝓝 t))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ i in u,
      |coefficientValue φ r v t - tracking (F i) (a i) r (p i) (g i) (w i)| < ε := by
  let D := |v|+1
  have hD : 0 < D := by unfold D; positivity
  filter_upwards [hc.coefficient t _ hw _ (div_pos (half_pos he) hD)] with r hr
  let K := φ r + t * Reference.shiftValue φ 1
  filter_upwards [hr, hg.abs.eventually_le_const (lt_add_one _),
    Metric.tendsto_nhds.mp (hg.const_mul K) _ (half_pos he)] with i hi hj hk
  let y := g i ((F i).position (p i))
  let c := (F i).correction (exp (-r)) (p i) (w i) / a i
  have ha : dist (K*y) (c*y) < ε/2 := by
    rw [Real.dist_eq, ← sub_mul, abs_mul, ← Real.dist_eq, dist_comm]
    exact (mul_le_mul_of_nonneg_left hj dist_nonneg).trans_lt ((lt_div_iff₀ hD).mp hi)
  change |K*v - c*y| < ε
  rw [← Real.dist_eq]
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add ((dist_comm ..).trans_lt hk) ha)).trans_eq
    (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
