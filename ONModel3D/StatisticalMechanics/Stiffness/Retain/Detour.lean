module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Region
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The weighted gradient at the representatives is bounded by the energy. Every
bond is used by few detours, and the weight pays for their number and for their
length, road.md (11). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open MeasureTheory
open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {η : SpinConfiguration N} {D L : Set Site} {x y : Site}

theorem one_le_weight (D : Set Site) (e : LatticeBond) : 1 ≤ weight D e := by
  have h : (1:ℝ) ≤ (2 * (reach D e.1 : ℝ) + 5) ^ 6 := one_le_pow₀ (by
    have : (0:ℝ) ≤ reach D e.1 := Nat.cast_nonneg _
    linarith)
  unfold weight
  linarith

/-- The gradient at the representatives, summed with the weights over a finite set
of bonds, is paid by finitely many bonds without low ends. -/
theorem detour_sum (hD : Tame (near L 2)) (hr : ∀ x, HasReach (near L 2) x) (u : Site → ℝ)
    (F : Finset LatticeBond) : ∃ F' : Finset LatticeBond, (∀ f ∈ F', f.1 ∉ L ∧ target f ∉ L) ∧
      ∑ e ∈ F, (u (agent (near L 2) (target e)) - u (agent (near L 2) e.1)) ^ 2 /
        weight (near L 2) e ≤ ∑ f ∈ F', (u (target f) - u f.1) ^ 2 := by
  let G (f : LatticeBond) : ℝ := 3 * (2 * (radius (near L 2) f.1 : ℝ) + 3) ^ 3
  have hG (f : LatticeBond) : 0 < G f := by positivity
  let g (f : LatticeBond) := (u (target f) - u f.1) ^ 2
  refine ⟨F.biUnion fun e => region L e.1, fun f hf => ?_, ?_⟩
  · obtain ⟨e, _, hf⟩ := Finset.mem_biUnion.mp hf
    exact (mem_region.mp hf).2.2
  have hone (e : LatticeBond) : (u (agent (near L 2) (target e)) - u (agent (near L 2) e.1)) ^ 2 /
      weight (near L 2) e ≤ ∑ f ∈ region L e.1, g f / G f := by
    have hw : weight (near L 2) e = (2 * (reach (near L 2) e.1 : ℝ) + 5) ^ 3 *
        (3 * (2 * (reach (near L 2) e.1 : ℝ) + 5) ^ 3) := by
      unfold weight
      ring
    rw [hw, div_mul_eq_div_div]
    refine (div_le_div_of_nonneg_right ((div_le_iff₀' (by positivity)).mpr
      (agent_jump hD e (hr _) u)) (by positivity)).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun f hf => div_le_div_of_nonneg_left (sq_nonneg _) (hG f) ?_
    have h1 : (radius (near L 2) f.1 : ℝ) ≤ reach (near L 2) e.1 := by
      exact_mod_cast reach_spec (hr e.1) (mem_region.mp hf).1
    have h2 : (0:ℝ) ≤ radius (near L 2) f.1 := Nat.cast_nonneg _
    simp only [G]
    gcongr
    norm_num
  refine (Finset.sum_le_sum fun e _ => hone e).trans ?_
  have hswap : ∑ e ∈ F, ∑ f ∈ region L e.1, g f / G f =
      ∑ f ∈ F.biUnion (fun e => region L e.1), ∑ e ∈ F.filter (fun e => f ∈ region L e.1),
        g f / G f := by
    refine Finset.sum_comm' fun e f => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun h => ⟨h, e, h⟩, fun h => h.1⟩
  rw [hswap]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (hG f), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hsub : F.filter (fun e => f ∈ region L e.1) ⊆
      move f.1 (box (radius (near L 2) f.1 + 1)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro e he
    refine Finset.mem_product.mpr ⟨Scalar.mem_cell_iff.mpr ?_, Finset.mem_univ _⟩
    exact_mod_cast (mem_region.mp (Finset.mem_filter.mp he).2).2.1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, move, Finset.card_map, Pressure.box_card, Finset.card_univ,
    Fintype.card_fin] at hc
  have hc' : ((F.filter fun e => f ∈ region L e.1).card : ℝ) ≤
      (2 * ((radius (near L 2) f.1 : ℝ) + 1) + 1) ^ 3 * 3 := by exact_mod_cast hc
  refine hc'.trans_eq ?_
  simp only [G]
  ring

/-- A bond without low ends has a conductance bounded below. -/
theorem conductance_ge (hβ : 0 ≤ β) (ht : 0 ≤ t) {f : LatticeBond} (h1 : f.1 ∉ low β E t η η)
    (h2 : target f ∉ low β E t η η) : 2 * β * t ^ 2 ≤ conductance β E η f := by
  simp only [low, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h1 h2
  have h3 := mul_le_mul h1.2 h2.1 ht (ht.trans h1.2)
  have h4 := mul_le_mul h2.2 h1.1 ht (ht.trans h2.2)
  rw [conductance, mul_comm 2 β, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  linarith only [h3, h4]

/-- road.md (11) over a finite set of bonds. -/
theorem detour_finite (hβ : 0 < β) (ht : 0 < t) (hD : Tame (obstacle β E t η η))
    (hr : ∀ x, HasReach (obstacle β E t η η) x) (u : Site → ℝ) (F : Finset LatticeBond) :
    ∃ F' : Finset LatticeBond, ∑ e ∈ F, (u (agent (obstacle β E t η η) (target e)) -
        u (agent (obstacle β E t η η) e.1)) ^ 2 / weight (obstacle β E t η η) e ≤
      (2 * β * t ^ 2)⁻¹ * ∑ e ∈ F', conductance β E η e * (u (target e) - u e.1) ^ 2 := by
  obtain ⟨F', hF, h⟩ := detour_sum hD hr u F
  refine ⟨F', h.trans ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [← div_eq_inv_mul, one_le_div (by positivity)]
  exact conductance_ge hβ.le ht.le (hF f hf).1 (hF f hf).2

theorem height_p_nonneg (hβ : 0 ≤ β) (η : SpinConfiguration N) (v : SpinSpace N) (x : Site) :
    0 ≤ height β 0 (amplitude v η) x := height_nonneg hβ le_rfl (fun _ => abs_nonneg _) x

theorem conductance_nonneg (hβ : 0 ≤ β) (E : Axes N) (η : SpinConfiguration N) (e : LatticeBond) :
    0 ≤ conductance β E η e :=
  mul_nonneg hβ (add_nonneg (mul_nonneg (height_p_nonneg hβ _ _ _) (height_p_nonneg hβ _ _ _))
    (mul_nonneg (height_p_nonneg hβ _ _ _) (height_p_nonneg hβ _ _ _)))

/-- road.md (11). -/
theorem detour_energy (hβ : 0 < β) (ht : 0 < t) (hD : Tame (obstacle β E t η η))
    (hr : ∀ x, HasReach (obstacle β E t η η) x) (u : Site → ℝ) :
    ∑' e : LatticeBond, ENNReal.ofReal ((u (agent (obstacle β E t η η) (target e)) -
        u (agent (obstacle β E t η η) e.1)) ^ 2 / weight (obstacle β E t η η) e) ≤
      ENNReal.ofReal (2 * β * t ^ 2)⁻¹ * energy β E η u := by
  have hc (e : LatticeBond) : 0 ≤ conductance β E η e * (u (target e) - u e.1) ^ 2 :=
    mul_nonneg (conductance_nonneg hβ.le E η e) (sq_nonneg _)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  obtain ⟨F', h⟩ := detour_finite hβ ht hD hr u F
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => div_nonneg (sq_nonneg _)
    (zero_le_one.trans (one_le_weight _ e))]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun e _ => hc e]
  exact mul_le_mul_right (sum_le_tsum F') _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
