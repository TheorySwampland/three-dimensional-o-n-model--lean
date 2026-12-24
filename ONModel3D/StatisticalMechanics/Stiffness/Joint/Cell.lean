module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Scale
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ContactEnergy
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic

/-! Moments of fields localized to a small tile. A localized test costs three
powers of the mesh in the mean square. The curl of a localized vector test loses
two powers because of the derivative of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase.Wick
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

/-- Multiply every component by a cutoff. -/
def cut {ι : Type} (χ : RealTest) (v : ι → RealTest) : ι → RealTest := fun a => testMul χ (v a)

theorem Compact.cut {ι : Type} {v : ι → RealTest} (hv : Compact v) (χ : RealTest) :
    Compact (cut χ v) := fun a => hasCompactSupport_testMul_right χ (hv a)

theorem exists_bound {ι : Type} [Fintype ι] (v : ι → RealTest) :
    ∃ M : ℝ, 0 < M ∧ ∀ a y, ‖v a y‖ ≤ M ∧ ∀ i, ‖axisDerivative i (v a) y‖ ≤ M := by
  choose C hC h using fun a => exists_test_derivative_bound (v a)
  refine ⟨∑ a, C a + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun a _ => (hC a).le) one_pos,
    fun a y => ?_⟩
  have h1 : C a ≤ ∑ a, C a + 1 := (Finset.single_le_sum (fun a _ => (hC a).le)
    (Finset.mem_univ a)).trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨(h a 0 y).1.trans h1, fun i => (h a i y).2.1.trans h1⟩

theorem dot_self_le_ball {u : Fin 3 → RealTest} {x : Point 2} {r L : ℝ} (hr : 0 < r)
    (hb : ∀ i y, ‖u i y‖ ≤ L) (hu : ∀ i y, r < ‖y - x‖ → u i y = 0) :
    dot u u ≤ 24 * r^3 * L^2 := by
  simp only [dot, ← sq]
  refine (Finset.sum_le_sum fun i _ => integral_sq_le_ball hr (hb i) (hu i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The square norm of the curl of a vector test on one tile. -/
theorem exists_curl_tile_bound {ψ : RealTest} (hout : ∀ x, 2 < ‖x‖ → ψ x = 0)
    (h : Fin 3 → RealTest) : ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ k : Site,
      dot (curl (cut (tile ψ ε hε k) h)) (curl (cut (tile ψ ε hε k) h)) ≤ C * ε := by
  obtain ⟨A, hA, h1⟩ := exists_tile_derivative_bound ψ
  obtain ⟨M, hM, h2⟩ := exists_bound h
  refine ⟨24 * 3^3 * (4 * A * M)^2, by positivity, fun ε hε he k => ?_⟩
  have hz (i : Fin 3) (y : Point 2) (hy : 2 * ε < ‖y - latticePoint ε k‖) :
      cut (tile ψ ε hε k) h i y = 0 := by
    have h3 : tile ψ ε hε k y = 0 := by
      by_contra hn
      have h4 := Metric.mem_closedBall.mp (tsupport_tile_subset hout hε k
        (subset_tsupport (⇑(tile ψ ε hε k)) hn))
      rw [dist_eq_norm] at h4
      exact h4.not_gt hy
    rw [cut, testMul_apply, h3, zero_mul]
  have hd (i j : Fin 3) (y : Point 2) :
      ‖axisDerivative i (cut (tile ψ ε hε k) h j) y‖ ≤ 2 * A * M / ε := by
    simp only [cut, axisDerivative_testMul, add_apply, testMul_apply]
    obtain ⟨h3, h4, -⟩ := h1 ε hε k i y
    obtain ⟨h5, h6⟩ := h2 j y
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h7 : A * M ≤ A * M / ε := (le_div_iff₀ hε).mpr (mul_le_of_le_one_right (by positivity) he)
    calc
      _ ≤ A / ε * M + A * M := add_le_add (mul_le_mul h4 h5 (norm_nonneg _) (by positivity))
        (mul_le_mul h3 (h6 i) (norm_nonneg _) hA.le)
      _ ≤ A * M / ε + A * M / ε := add_le_add (le_of_eq (by ring)) h7
      _ = _ := by ring
  have ho : IsOpen {y : Point 2 | 2 * ε < ‖y - latticePoint ε k‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have h8 := dot_self_le_ball (u := curl (cut (tile ψ ε hε k) h)) (x := latticePoint ε k)
    (r := 3 * ε) (L := 4 * A * M / ε) (by positivity) (fun i y => ?_) fun i y hy => ?_
  · refine h8.trans_eq ?_
    field_simp
  · refine (norm_sub_le _ _).trans ((add_le_add (hd _ _ y) (hd _ _ y)).trans_eq (by ring))
  · have hy' : y ∈ {y : Point 2 | 2 * ε < ‖y - latticePoint ε k‖} := by
      change 2 * ε < _
      linarith only [hy, hε]
    change axisDerivative (i+1) _ y - axisDerivative (i+2) _ y = 0
    rw [axisDerivative_zero_on ho (hz _) _ y hy', axisDerivative_zero_on ho (hz _) _ y hy',
      sub_zero]

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} (S : System 𝒜 κ c m)

/-- A mesh in the unit interval with the label of a tile. -/
abbrev Tile : Type := {ε : ℝ // 0 < ε ∧ ε ≤ 1} × Site

variable {S}

theorem hasScale_cell {v : Test} (hv : Compact v) : HasScale S (fun i : Tile => i.1.val^3)
    fun i => S.field (cut (enlarge i.1.val i.1.property.1 i.2) v) := by
  obtain ⟨M, hM, hb⟩ := exists_bound v
  have hz (i : Tile) (a) (y : Point 2) (hy : 4 * i.1.val < ‖y - latticePoint i.1.val i.2‖) :
      cut (enlarge i.1.val i.1.property.1 i.2) v a y = 0 := by
    rw [cut, testMul_apply, enlarge_zero i.1.property.1 i.2 y hy, zero_mul]
  have hn (i : Tile) (a) (y : Point 2) :
      ‖cut (enlarge i.1.val i.1.property.1 i.2) v a y‖ ≤ M := by
    have h := enlarge_mem i.1.val i.1.property.1 i.2 y
    rw [cut, testMul_apply, norm_mul, Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (hb a y).1
  have hc (i : Tile) := hv.cut (enlarge i.1.val i.1.property.1 i.2)
  have h1 : HasScale S (fun i : Tile => i.1.val^3) fun i => S.field (cur fun j =>
      cut (enlarge i.1.val i.1.property.1 i.2) v (some j)) := by
    intro n
    obtain ⟨A, hA, h⟩ := S.current_bound n
    refine ⟨A * (24 * 4^3 * M^2)^n, by positivity, fun i => (h _ fun j => hc i (some j)).trans ?_⟩
    have hi := i.1.property.1
    have h2 := dot_self_le_ball (by positivity : 0 < 4 * i.1.val) (fun j => hn i (some j))
      fun j => hz i (some j)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dot_self_nonneg _) h2 n) hA.le).trans_eq ?_
    dsimp only
    rw [mul_assoc A, ← mul_pow]
    congr 2
    ring
  have h2 : HasScale S (fun i : Tile => i.1.val^3) fun i => S.field (spin
      (cut (enlarge i.1.val i.1.property.1 i.2) v none)) := by
    intro n
    obtain ⟨B, hB, h⟩ := S.spin_bound n
    refine ⟨B * (4^5 * M^2)^n, by positivity, fun i => ?_⟩
    have hi := i.1.property.1
    refine (h _ (4 * i.1.val) M (by positivity) hM.le _ (hn i none) (hz i none)).trans ?_
    dsimp only
    rw [mul_assoc B, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hB.le
    have h3 : i.1.val^5 ≤ i.1.val^3 := pow_le_pow_of_le_one hi.le i.1.property.2 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4^5 * M^2)
    refine (le_of_eq ?_).trans h4
    ring
  refine fun n => ?_
  obtain ⟨C, hC, h3⟩ := h1.add (fun i => pow_nonneg i.1.property.1.le 3) h2 n
  refine ⟨C, hC, fun i => ?_⟩
  dsimp only
  rw [eq_cur_add_spin (cut (enlarge i.1.val i.1.property.1 i.2) v), map_add]
  exact h3 i

theorem hasScale_curl {ψ : RealTest} (hout : ∀ x, 2 < ‖x‖ → ψ x = 0) {h : Fin 3 → RealTest}
    (hh : Compact h) : HasScale S (fun i : Tile => i.1.val)
      fun i => S.field (cur (curl (cut (tile ψ i.1.val i.1.property.1 i.2) h))) := by
  obtain ⟨C, hC, h1⟩ := exists_curl_tile_bound hout h
  intro n
  obtain ⟨A, hA, h2⟩ := S.current_bound n
  refine ⟨A * C^n, by positivity, fun i => (h2 _ (compact_curl (hh.cut _))).trans ?_⟩
  rw [mul_assoc A, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dot_self_nonneg _)
    (h1 _ i.1.property.1 i.1.property.2 i.2) n) hA.le

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
