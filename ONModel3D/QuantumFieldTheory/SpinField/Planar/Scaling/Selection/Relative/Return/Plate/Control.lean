module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Pool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the protected partners in the plane. Every selected
dipole remains an admissible dipole of the original volume tile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open MeasureTheory NonGaussian
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open StatisticalMechanics.PhaseDiagram
open Current.Twist.Row Current.Twist.Row.Label.Moment
open Thermal.Length
open Thermal.Length.Return (Active)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I J} {q : I → ℝ} {P : Site → I}
    {t i v m k s l : ℕ} {p : Subdivision m k} {z : Site}
    {b g ρ F Z E c u C : ℝ} {β : Band} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem restrict (h : Controls ν G q P (Jump.tile t z) m s l b g u C) :
    Controls ν G q P (plate t z) m s l b g u C := by
  have hs := plate_subset t z
  refine ⟨fun j hj => h.full j (hs hj),h.spacing,h.unit,?_⟩
  intro X Y W N H f hH he hp hm hn ha hw ht hj
  refine h.place hH he hp hm hn (fun j h => hs (ha j h)) (fun j h => hs (hw j h))
    (fun j h => hs (ht j h)) ?_
  intro j h
  have hh := hj j h
  exact ⟨hs hh.inside,hh.lower,hh.upper,hh.small,hh.large⟩

theorem pool (h : Layer p t i v) (a : Prices p ρ F Z E c) (hint : Remote.Inner β c t) :
    ∃ g, Nonempty (Sheet.Pool (XY.freeState β) (p.radius i) (a.bins v) g) := by
  have hν := Active.band β
  apply Sheet.find_pool hν (p.radius_pos i)
  refine (hν.magnetic_order.antitone (p.index_bound i)).trans ((h.axial_bound β).trans ?_)
  refine (mul_le_mul_of_nonneg_right (a.interval_bound v) (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (axial_floor hint (by have := h.small;omega)) (by positivity)

theorem pool_lower (h : Layer p t i v) (a : Prices p ρ F Z E c) (hint : Remote.Inner β c t)
    (pool : Sheet.Pool (XY.freeState β) (p.radius i) (a.bins v) g) :
    c * Weak.level β t ^ 2 ≤ g := by
  refine (axial_floor hint (r := 6*p.radius i) (by have := h.small;omega)).trans ?_
  exact (le_mul_of_one_le_left ((Active.band β).axial_nonneg _)
    (by norm_num : (1:ℝ) ≤ 2)).trans pool.lower

theorem controls (h : Layer p t i v) (a : Prices p ρ F Z E c) (hρ : 0 ≤ ρ) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (hr : Charge.Regular (amplitude (XY.freeState β)) (-ρ) F t)
    (hint : Remote.Inner β c t)
    (hf : Factory (XY.freeState β) G q P z t m k ρ Z E)
    (pool : Sheet.Pool (XY.freeState β) (p.radius i) (a.bins v) g)
    (hg : 0 < g) :
    let Q := (p.radix:ℝ)^v
    Controls (XY.freeState β) G q P (plate t z) m (p.radius i) (p.mesh i)
      (a.charge*Q^ρ*amplitude (XY.freeState β) t) g
      (Z*axial (XY.freeState β) (2^p.index i)) (a.cost*Q^6) := by
  intro Q
  have hν := Active.band β
  have hQ : 1 ≤ Q := one_le_pow₀ (by exact_mod_cast p.radix_pos)
  have ha := h.charge a hν hρ hF hZ hr
  have hs := a.bounds hQ
  apply restrict
  apply hf (p.index i) (p.radius i) (p.bound i) (p.mesh i) _ _ _
    (a.multiplier*Q^3) le_rfl h.small (Nat.mul_le_mul_right _ p.spread)
    (p.mesh_eq i).ge hg pool.lower _ ha.1 ha.2 _ _ hs.1 (a.base.trans hs.2)
  · have hd := p.decrease hν _ (p.radius_pos i)
    rw [Subdivision.bound]
    exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans
      ((le_of_eq (by ring : 2*(threshold m * axial (XY.freeState β) (6*p.radius i)) =
        threshold m * (2*axial (XY.freeState β) (6*p.radius i)))).trans
        (mul_le_mul_of_nonneg_left pool.lower (threshold_pos m).le))
  · exact one_le_mul_of_one_le_of_one_le a.multiplier_one (one_le_pow₀ hQ)
  have hp := zero_lt_one.trans_le hQ
  have ht := zero_lt_one.trans_le a.multiplier_one
  calc
    _ ≤ Z * (magneticPrice p * Q^3 * Weak.level β t ^ 2) :=
      mul_le_mul_of_nonneg_left (h.axial_bound β) (zero_le_one.trans hZ)
    _ = Z * magneticPrice p * (Q^3 * Weak.level β t ^ 2) := by ring
    _ ≤ a.multiplier * c * (Q^3 * Weak.level β t ^ 2) :=
      mul_le_mul_of_nonneg_right a.decrease (by positivity)
    _ = a.multiplier * Q^3 * (c * Weak.level β t ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pool_lower h a hint pool) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
