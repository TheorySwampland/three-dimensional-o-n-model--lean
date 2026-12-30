module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The radial contraction is compact as soon as the vectors of bounded energy are bounded
combinations of finitely many vectors with coefficients that commute with a small disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Conjugation E} {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E} {M : ℝ → VonNeumannAlgebra E}

/-- Heated vectors are almost finite combinations over the commutant of a small disk, the
conjugation moves this commutant into a disk, and heat of bounded local orbits converges. -/
structure Pinched (J : Conjugation E) (p : ℝ → E →L[ℂ] E) (M : ℝ → VonNeumannAlgebra E) : Prop where
  exchange : ∀ r, 0 < r → ∀ A ∈ (M r).commutant, J.push A ∈ M r⁻¹
  settle : ∀ (W : Ultrafilter E) (r : ℝ), 0 < r → ∀ X : E → E →L[ℂ] E, (∀ i, X i ∈ M r) → (∀ i, ‖X i‖ ≤ 1) →
    ∀ (f : E) (u : ℝ), 0 < u → u ≤ 1 → ∃ y, Tendsto (fun i => p (u / 2) (X i f)) W (𝓝 y)
  pinch : ∀ q η : ℝ, 0 < q → 0 < η → ∃ r, 0 < r ∧ ∃ (n : ℕ) (f : Fin n → E), ∀ y, ‖y‖ ≤ 1 →
    ∃ Z : Fin n → E →L[ℂ] E, (∀ k, Z k ∈ (M r).commutant ∧ ‖Z k‖ ≤ 1) ∧ ‖p q y - ∑ k, Z k (f k)‖ ≤ η

namespace Pinched
variable (D : Pinched J p M) (h : Heats J l p)
include D h

private theorem heat_radial (W : Ultrafilter E) {x : E → E} (hx : ∀ i, ‖x i‖ ≤ 1)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ y, Tendsto (fun i => p (u / 2) (radial J l p r (x i))) W (𝓝 y) := by
  have hq : 0 < (1 - r) / (1 + r) := div_pos (by linarith [hr.2]) (by linarith [hr.1])
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1, hr.2.le⟩
  let v (i : E) := radial J l p r (x i)
  choose y hy using fun i => show ∃ y, ‖y‖ ≤ 1 ∧ J.act (v i) = p ((1 - r) / (1 + r)) y from
    ⟨_, by
      rw [(l _).norm_map, J.push_apply, J.act.norm_map]
      exact (h.contract _ hq.le _).trans (by rw [J.act.norm_map, J.act.norm_map]; exact hx i),
      (h.radial_mirror hr' (x i)).trans (h.radial_swap hr' (J.act (x i))).symm⟩
  refine converges_of_near W fun η hη => ?_
  obtain ⟨s, hs, n, f, hf⟩ := D.pinch _ η hq hη
  choose Z hZ hZn using fun i => hf (y i) (hy i).1
  have hc (k : Fin n) := D.settle W s⁻¹ (inv_pos.mpr hs) (fun i => J.push (Z i k))
    (fun i => D.exchange s hs _ (hZ i k).1) (fun i => (J.push_norm_le _).trans (hZ i k).2) (J.act (f k)) u hu hu'
  choose c hc using hc
  refine ⟨fun i => ∑ k, p (u / 2) (J.push (Z i k) (J.act (f k))), fun i => ?_, ∑ k, c k,
    tendsto_finsetSum _ fun k _ => hc k⟩
  have hw : ∑ k, p (u / 2) (J.push (Z i k) (J.act (f k))) = p (u / 2) (J.act (∑ k, Z i k (f k))) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [J.push_apply, J.twice]
  change ‖p (u / 2) (v i) - ∑ k, p (u / 2) (J.push (Z i k) (J.act (f k)))‖ ≤ η
  rw [hw, ← map_sub]
  refine (h.contract _ (by positivity) _).trans ?_
  rw [← J.act.norm_map, map_sub, J.twice, (hy i).2]
  exact hZn i

/-- The radial contraction is a compact operator. -/
theorem compact {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : IsCompactOperator (radial J l p r) := by
  have hs : Real.sqrt r ∈ Ioo (0:ℝ) 1 := by
    refine ⟨Real.sqrt_pos.mpr hr.1, ?_⟩
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact hr.2
  have hs' : Real.sqrt r ∈ Ioc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hq : 0 < (1 - Real.sqrt r) / (1 + Real.sqrt r) := div_pos (by linarith [hs.2]) (by linarith [hs.1])
  set q := (1 - Real.sqrt r) / (1 + Real.sqrt r) with hqd
  have hu : 0 < min 1 (2 * q) := lt_min one_pos (by positivity)
  have hqu : 0 ≤ q - min 1 (2 * q) / 2 := by linarith [min_le_right 1 (2 * q)]
  have hT (W : Ultrafilter E) (x : E → E) (hx : ∀ i, ‖x i‖ ≤ 1) : ∃ y, Tendsto (fun i => radial J l p r (x i)) W (𝓝 y) := by
    obtain ⟨y, hy⟩ := D.heat_radial h W hx hs hu (min_le_left _ _)
    let L := (J.push (p q)).comp (((l (Real.log ((1 + Real.sqrt r) ^ 2 / (4 * Real.sqrt r)))).toLinearIsometry.toContinuousLinearMap).comp
      (p (q - min 1 (2 * q) / 2)))
    refine ⟨L y, ((L.continuous.tendsto y).comp hy).congr fun i => ?_⟩
    have he := h.radial_mul hs' hs' (x i)
    rw [Real.mul_self_sqrt hr.1.le] at he
    change J.push (p q) (l _ (p (q - min 1 (2 * q) / 2) (p (min 1 (2 * q) / 2) _))) = _
    rw [← h.add _ _ hqu (by positivity), sub_add_cancel, ← he, radial_apply _ (radial J l p _ _)]
  have hb : TotallyBounded (radial J l p r '' Metric.closedBall 0 1) := by
    classical
    refine totallyBounded_iff_ultrafilter.mpr fun W hW => ?_
    have hm : radial J l p r '' Metric.closedBall 0 1 ∈ W := le_principal_iff.mp hW
    let x (z : E) : E := if hz : z ∈ radial J l p r '' Metric.closedBall 0 1 then hz.choose else 0
    obtain ⟨y, hy⟩ := hT W x fun z => by
      by_cases hz : z ∈ radial J l p r '' Metric.closedBall 0 1
      · simpa only [x, dite_eq_left hz, mem_closedBall_zero_iff] using hz.choose_spec.1
      · simp only [x, dite_eq_right hz, norm_zero, zero_le_one]
    have hi : Tendsto id (W : Filter E) (𝓝 y) := by
      refine hy.congr' ?_
      filter_upwards [hm] with z hz
      simpa only [x, dite_eq_left hz, id] using hz.choose_spec.2
    exact cauchy_nhds.mono hi
  refine ⟨_, hb.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:E) one_pos] with x hx
  exact subset_closure (mem_image_of_mem _ hx)

end Pinched

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
