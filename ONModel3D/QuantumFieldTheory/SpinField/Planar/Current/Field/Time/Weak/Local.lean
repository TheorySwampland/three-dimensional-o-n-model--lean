module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Exception
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exceptional subset on a single ordinary window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (response response_nonneg pairResponse pairResponse_nonneg)
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open Scaling.Thermal.Length
open Twist.Row
open Twist.Row.Jump (tile mem_tile tile_card tile_size)
open scoped ENNReal

variable {t s : ℕ} {z : Site} {C K U ρ : ℝ}
open Filter
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian.Relative (block duration)
open Scaling.Thermal.Length.Weak (level level_pos level_sq ghost)
open NonGaussian.Bridge.Prediction (mem_region)

variable {L : ℕ} {P : Side} {o : Cube P} {q : Cube P → ℝ} {F e H : ℝ}
variable {S : Finset (Cube P)} {h u f R A : ℝ}

/-- Bulk times and the triangle estimate give a deterministic exceptional set.
The starting point may be anywhere on the torus. -/
theorem local_bound (hx : ExchangeAt) (ho : Ordinary P q o z t e H)
    (hq : 0 ≤ q) (huq : q ≤ 1) (he : 0 < e) (hh : 0 ≤ h) (ht : 1 ≤ t)
    (hH : 0 ≤ H) (hu : 0 < u) (hu' : u ≤ 1) (hf : 0 < f) (hR : 1 ≤ R)
    (hs : f^2/u ≤ e/2*density t) (x : Cube P) :
    let W := ghost (Region.graph P) S hh
    let Q := Source.table q u
    let p := Region.place o
    (∀ i ∈ tile t z, NonGaussian.Bridge.response W Q (some (p i)) none ≤ f) →
    (∑ i ∈ tile t z, ∑ j ∈ tile t z, point W Q (some (p j)) none (some (p i))) ≤
      A * f * ((tile t z).card:ℝ) * (t:ℝ)^3 * amplitude (XY.freeState betaChi) t →
    ∃ E ⊆ tile t z, (E.card:ℝ) ≤ A*(t:ℝ)^3/R ∧
      (∑ i ∈ tile t z \ E, point W Q (some x) none (some (p i))) ≤
        8*(H+343)*R*f*unit t/(e/2*density t) * Jump.mean (Region.graph P) q p (tile t z) x := by
  intro W Q p hcap havg
  let G := Region.graph P
  have hn : 0 < ((tile t z).card:ℝ) := by
    rw [tile_card]
    exact (pow_pos (Nat.cast_pos.mpr ht) _).trans_le (tile_size ht).1
  have hvol : ((tile t z).card:ℝ) ≤ 343*(t:ℝ)^3 := by
    rw [tile_card]
    exact (tile_size ht).2
  refine select (T := fun i => point W Q (some x) none (some (p i)))
    (G := fun i => NonGaussian.Bridge.response G q x (p i))
    (Z := fun i j => pairResponse G q x (p j) (p i))
    (V := fun i j => point W Q (some (p j)) none (some (p i)))
    hR hf (amplitude_pos free_at_chi t) hn hvol
    (mul_pos (half_pos he) (density_pos ht)) (by norm_num : (0:ℝ) ≤ 8)
    hH (fun i => response_nonneg G q ..) (fun i j => pairResponse_nonneg G hq ..)
    (fun i j => point_nonneg W Q ..) havg (ho.time x) ?_
  intro i hi j hj
  have hh' := hx G S hh hq huq hu hu' x (p j) (p i) (ho.full i hi) (ho.full j hj)
  let m := fun i => NonGaussian.Bridge.response W Q (some (p i)) none
  have hw : m i * m j / u ≤ e/2*density t := by
    refine le_trans ?_ hs
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul (hcap i hi) (hcap j hj)
      (response_nonneg W Q ..) hf.le) hu.le
  have hlo : e/2*density t ≤ NonGaussian.Bridge.response G q (p i) (p j) - m i*m j/u :=
    (le_sub_iff_add_le.mpr ((add_le_add le_rfl hw).trans
      ((by ring : e/2*density t+e/2*density t = e*density t).le.trans (ho.lower i hi j hj))))
  exact (mul_le_mul_of_nonneg_right hlo (point_nonneg W Q ..)).trans (hh'.trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (hcap i hi) (pairResponse_nonneg G hq ..))
      le_rfl) (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
