module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Tile
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Potential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The balanced potential has small weighted averages over the tiles far away,
continuity/balance.md (2). The energies of the tiles move to one fixed tile, where
they are the energy on a shell far outside the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Compact (bulk sample Within Source)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology
open Retain (stretch stretch_pos)
open Stiffness.Geometry (cube mem_cube bondsIn mem_bondsIn)

variable {N : ℕ+} {β c d₀ : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n L : ℕ}

theorem cube_eq_move (a : Site) (R : ℕ) : cube a R = move a (cube 0 R) := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by abel⟩
  rw [mem_move, mem_cube, mem_cube]
  refine forall_congr' fun j => ?_
  rw [Pi.add_apply, Pi.zero_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem card_cube (a : Site) (R : ℕ) : (cube a R).card = R ^ 3 := by
  rw [cube, Fintype.card_piFinset]
  simp

theorem rise_shift (hβ : 0 ≤ β) (R : ℕ) (P : Finset Site) (a : Site) (f : LatticeBond)
    (η : SpinConfiguration N) : rise β E (bulk β E R (move a P) 1) (moveBond a f) η =
      rise β E (bulk β E R P 1) f (shift a η) := by
  rw [rise, rise, target_moveBond]
  have h1 : (moveBond a f).1 = a + f.1 := rfl
  rw [h1, bulk_shift hβ, bulk_shift hβ]
  refine congrArg (· * _) ?_
  change β * (_ * height β 0 _ (target (moveBond a f)) + height β 0 _ (target (moveBond a f)) * _) = _
  rw [target_moveBond]
  change β * (height β 0 _ (a + f.1) * _ + _ * height β 0 _ (a + f.1)) = _
  simp only [← Retain.height_shift hβ]
  rfl

theorem integral_rise_shift (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (R : ℕ) (P : Finset Site)
    (a : Site) (f : LatticeBond) :
    ∫ η, rise β E (bulk β E R (move a P) 1) (moveBond a f) η ∂(shade E ν).toMeasure =
      ∫ η, rise β E (bulk β E R P 1) f η ∂(shade E ν).toMeasure := by
  simp only [rise_shift hβ]
  have h := Cut.shade_shift (E := E) ht a
  have hm : Measurable (rise β E (bulk β E R P 1) f) :=
    (measurable_conductance hβ E f).mul (((measurable_bulk hβ E R P 1 _).sub
      (measurable_bulk hβ E R P 1 _)).pow_const 2)
  have h1 := integral_map (μ := (shade E ν).toMeasure) h.measurable.aemeasurable
    (f := rise β E (bulk β E R P 1) f) hm.aestronglyMeasurable
  rw [h.map_eq] at h1
  exact h1.symm

/-- A sum over tiles and bonds covers every bond a bounded number of times. -/
theorem sum_tiles_le (S : Finset Site) (n L : ℕ) {R : ℕ} (hR : max 1 (Span.reach n) ≤ R)
    {r : LatticeBond → ℝ} (hr : ∀ e, 0 ≤ r e) : ∃ F : Finset LatticeBond,
      (∀ f ∈ F, ∃ z ∈ S, ∃ e ∈ base n L R, f = moveBond (-((R:ℤ) • z)) e) ∧
        ∑ z ∈ S, ∑ e ∈ base n L R, r (moveBond (-((R:ℤ) • z)) e) ≤ (4 * L + 5) ^ 3 * ∑ f ∈ F, r f := by
  classical
  let φ (p : Site × LatticeBond) : LatticeBond := moveBond (-((R:ℤ) • p.1)) p.2
  let F := (S ×ˢ base n L R).image φ
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  refine ⟨F, fun f hf => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := F)
    (fun p hp => Finset.mem_image_of_mem φ hp), Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have h1 : ∑ p ∈ (S ×ˢ base n L R).filter (fun p => φ p = f), r (moveBond (-((R:ℤ) • p.1)) p.2) =
      ((S ×ˢ base n L R).filter (fun p => φ p = f)).card * r f := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact congrArg r (Finset.mem_filter.mp hp).2
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (hr f)
  let T := (S ×ˢ base n L R).filter (fun p => φ p = f)
  rcases T.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · change ((T.card : ℕ) : ℝ) ≤ _
    rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  have hbox {p : Site × LatticeBond} (hp : p ∈ T) (j : Fin 3) :
      |f.1 j + R * p.1 j| ≤ (L + 1) * R := by
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hp
    have h4 := (mem_bondsIn.mp (Finset.mem_product.mp h2).2).1
    rw [Pressure.box_mem_iff] at h4
    have h5 := h4 j
    have h6 : f.1 = -((R:ℤ) • p.1) + p.2.1 := (congrArg Prod.fst h3).symm
    have h7 : f.1 j = -((R:ℤ) * p.1 j) + p.2.1 j := congrFun h6 j
    have h8 : (Span.reach n : ℤ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hR
    rw [h7, abs_le]
    push_cast at h5
    constructor <;> linarith [h5.1, h5.2]
  have h2 : T.card ≤ (box (2 * (L + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1 - p₀.1) (fun p hp => ?_) fun p hp q hq h => ?_
    · rw [Finset.mem_coe, Pressure.box_mem_iff]
      intro j
      have h3 := abs_le.mp (hbox hp j)
      have h4 := abs_le.mp (hbox hp₀ j)
      have hR2 : (0:ℤ) < R := by exact_mod_cast hR1
      change -((2 * (L + 1) : ℕ) : ℤ) ≤ p.1 j - p₀.1 j ∧ p.1 j - p₀.1 j ≤ ((2 * (L + 1) : ℕ) : ℤ)
      push_cast
      constructor
      · by_contra hn
        have h5 : p.1 j - p₀.1 j + 2 * (L + 1) + 1 ≤ 0 := by linarith [not_le.mp hn]
        nlinarith [h3.1, h4.2]
      · by_contra hn
        have h5 : 2 * ((L:ℤ) + 1) + 1 ≤ p.1 j - p₀.1 j := by linarith [not_le.mp hn]
        nlinarith [h3.2, h4.1]
    · have h3 : p.1 = q.1 := sub_left_injective h
      have h4 : φ p = φ q := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      refine Prod.ext h3 ((moveBond (-((R:ℤ) • p.1))).injective ?_)
      nth_rw 2 [h3]
      exact h4
  have h3 : ((T.card : ℕ) : ℝ) ≤ ((box (2 * (L + 1))).card : ℕ) := by exact_mod_cast h2
  refine h3.trans_eq ?_
  rw [Pressure.box_card]
  push_cast
  ring

/-- The number of the tiles in a ball. -/
theorem card_tiles_le {S : Finset Site} {R : ℕ} {l : ℝ} (hR : 1 ≤ R) (hl : 1 ≤ l)
    (hS : ∀ z ∈ S, dist ((R:ℤ) • z) 0 ≤ 3 * l * R) : (S.card : ℝ) ≤ 343 * l ^ 3 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have h7 : S ⊆ box ⌊3 * l⌋₊ := fun z hz => by
    rw [Pressure.box_mem_iff]
    intro j
    have h8 := (dist_le_pi_dist ((R:ℤ) • z) 0 j).trans (hS z hz)
    rw [Pi.zero_apply, dist_zero_right, Int.norm_eq_abs, Pi.smul_apply, smul_eq_mul] at h8
    push_cast at h8
    rw [abs_mul, abs_of_pos hR0, mul_comm] at h8
    have h9 : |(z j : ℝ)| ≤ 3 * l := le_of_mul_le_mul_right h8 hR0
    have h10 : |z j| ≤ (⌊3 * l⌋₊ : ℤ) := by
      rw [Int.abs_eq_natAbs]
      have h11 : ((z j).natAbs : ℝ) ≤ 3 * l := by
        rwa [Nat.cast_natAbs, Int.cast_abs]
      exact_mod_cast Nat.le_floor h11
    exact abs_le.mp h10
  have h9 := Finset.card_le_card h7
  rw [Pressure.box_card] at h9
  have h10 : (S.card : ℝ) ≤ (2 * (⌊3 * l⌋₊ : ℝ) + 1) ^ 3 := by exact_mod_cast h9
  have h11 := Nat.floor_le (by positivity : 0 ≤ 3 * l)
  refine h10.trans ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ 7 * l) 3).trans_eq ?_)
  ring

theorem smallMeans (hβ : 0 ≤ β) (hν : IsPhase β ν) (hL : 1 ≤ L) (hc : 0 < c) (hd : 0 < d₀)
    (hs : Span.HasSpan β E ν n) (hdec : Span.HasDecay β E ν E.p) (h : Shell.Decays β E ν) :
    SmallMeans β E ν n c d₀ L := by
  obtain ⟨A, b, hA, hb, h1⟩ := exists_tile_bound (c := c) (d₀ := d₀) hβ hL hc hd hs hdec
  obtain ⟨C, hC, h2⟩ := exists_annulus h hβ 1
  obtain ⟨K, hK, h3⟩ := Retain.exists_stretch_pow hb 14
  refine ⟨1/100, A * ((4 * L + 5) ^ 3 * C + 343 * K), 8 * (L + 1), by norm_num, ?_⟩
  filter_upwards [h2, eventually_ge_atTop (max 1 (Span.reach n))] with R hR hR' g hg l hl hl' S hS
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast (le_max_left _ _).trans hR'
  have hR0 : (0:ℝ) < R := by linarith
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hl8 : 8 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  let P := cube 0 R
  let r (e : LatticeBond) : ℝ := ∫ η, rise β E (bulk β E R P 1) e η ∂(shade E ν).toMeasure
  have hr (e) : 0 ≤ r e := integral_nonneg fun η => rise_nonneg hβ _ e η
  let s := stretch b R
  have hs0 : 0 ≤ s := (stretch_pos _ _).le
  have hterm (z : Site) : ∫ η, ((∑ x ∈ cube ((R:ℤ) • z) R, height β 0 (amplitude E.p η) x *
      balanced β E n c d₀ L R g x η) / (R:ℝ) ^ 3) ^ 2 ∂(shade E ν).toMeasure ≤
        A * ((∑ e ∈ base n L R, r (moveBond (-((R:ℤ) • z)) e)) / R + (R:ℝ) ^ 4 * s) := by
    refine (h1 R hR' g hg _ (by rw [card_cube]; push_cast; rfl)).trans_eq ?_
    refine congrArg (fun t => A * (t / R + (R:ℝ) ^ 4 * s)) (Finset.sum_congr rfl fun e _ => ?_)
    rw [cube_eq_move]
    have h4 := integral_rise_shift (E := E) hβ hν.stationary R P ((R:ℤ) • z) (moveBond (-((R:ℤ) • z)) e)
    have h5 : moveBond ((R:ℤ) • z) (moveBond (-((R:ℤ) • z)) e) = e :=
      Prod.ext (add_neg_cancel_left _ _) rfl
    rwa [h5] at h4
  refine (Finset.sum_le_sum fun z _ => hterm z).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨F, hF, h4⟩ := sum_tiles_le S n L hR' hr
  have h5 : ∑ f ∈ F, r f ≤ C * R * l ^ (-(1/100) : ℝ) := by
    have h6 : ∀ f ∈ F, l * R / 8 ≤ dist f.1 0 ∧ dist f.1 0 ≤ 8 * l * R := fun f hf => by
      obtain ⟨z, hz, e, he, rfl⟩ := hF f hf
      obtain ⟨h7, h8⟩ := hS z hz
      have h9 : dist e.1 0 ≤ (L + 1) * R := by
        rw [dist_pi_le_iff (by positivity)]
        intro j
        have h10 := (Pressure.box_mem_iff _ _).mp (mem_bondsIn.mp he).1 j
        have h11 : (Span.reach n : ℤ) ≤ R := by exact_mod_cast (le_max_right _ _).trans hR'
        rw [Pi.zero_apply, dist_zero_right, Int.norm_eq_abs, abs_le]
        push_cast at h10
        have h12 : -(((L:ℤ) + 1) * R) ≤ e.1 j ∧ e.1 j ≤ ((L:ℤ) + 1) * R := by
          constructor <;> linarith [h10.1, h10.2]
        exact_mod_cast h12
      have h10 : (moveBond (-((R:ℤ) • z)) e).1 = e.1 - (R:ℤ) • z := by
        change -((R:ℤ) • z) + e.1 = _
        abel
      rw [h10, dist_zero_right]
      rw [dist_zero_right] at h7 h8 h9
      have h11 := norm_sub_norm_le ((R:ℤ) • z) e.1
      have h12 := norm_sub_le e.1 ((R:ℤ) • z)
      rw [norm_sub_rev] at h11
      have h13 : ((L:ℝ) + 1) * R ≤ l / 8 * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
      constructor <;> nlinarith
    have h7 := hR P 1 ⟨fun x hx => ?_, fun x => by simp⟩ l hl8 hl' F h6
    · refine (Finset.sum_le_sum fun e _ => (le_of_eq ?_)).trans h7
      refine integral_env ((measurable_conductance hβ E e).mul (((measurable_bulk hβ E R P 1 _).sub
        (measurable_bulk hβ E R P 1 _)).pow_const 2)) fun σ => ?_
      rw [rise, rise, bulk_cover, bulk_cover]
      refine congrArg (· * _) ?_
      exact Walk.conductance_cover β E e σ
    · rw [one_mul, Pressure.box_mem_iff]
      intro j
      have h8 := mem_cube.mp hx j
      rw [Pi.zero_apply] at h8
      constructor <;> linarith [h8.1, h8.2]
  have h6 : (S.card : ℝ) ≤ 343 * (R:ℝ) ^ 9 := by
    have h8 := card_tiles_le (l := l) ((le_max_left _ _).trans hR') (by linarith) fun z hz => (hS z hz).2
    have h9 : l ≤ (R:ℝ) ^ 3 := by
      refine hl'.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (201/100:ℝ) ≤ 3)).trans_eq ?_)
      exact_mod_cast Real.rpow_natCast (R:ℝ) 3
    refine h8.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le h9 3) (by norm_num)).trans_eq ?_)
    ring
  have h7 : (R:ℝ)⁻¹ ≤ l ^ (-(1/100) : ℝ) := by
    rw [Real.rpow_neg hl0.le]
    refine inv_anti₀ (by positivity) ?_
    refine (Real.rpow_le_rpow hl0.le hl' (by norm_num)).trans ?_
    rw [← Real.rpow_mul hR0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans_eq (Real.rpow_one _)
  have h8 : (S.card : ℝ) * ((R:ℝ) ^ 4 * s) ≤ 343 * K * l ^ (-(1/100) : ℝ) := by
    have h9 := h3 R hR0.le
    have h10 : stretch (b / 2) R ≤ 1 := Retain.stretch_le_one (half_pos hb).le hR0.le
    have h11 : (R:ℝ) ^ 13 * s ≤ K * (R:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hR0]
      calc (R:ℝ) ^ 13 * s * R = (R:ℝ) ^ 14 * stretch b R := by ring
        _ ≤ K * stretch (b / 2) R := h9
        _ ≤ K := mul_le_of_le_one_right (by linarith) h10
    calc (S.card : ℝ) * ((R:ℝ) ^ 4 * s) ≤ 343 * (R:ℝ) ^ 9 * ((R:ℝ) ^ 4 * s) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = 343 * ((R:ℝ) ^ 13 * s) := by ring
      _ ≤ 343 * (K * (R:ℝ)⁻¹) := by gcongr
      _ ≤ 343 * (K * l ^ (-(1/100) : ℝ)) := by gcongr
      _ = _ := by ring
  have h9 : (∑ z ∈ S, ∑ e ∈ base n L R, r (moveBond (-((R:ℤ) • z)) e)) / R ≤
      (4 * L + 5) ^ 3 * C * l ^ (-(1/100) : ℝ) := by
    rw [div_le_iff₀ hR0]
    refine h4.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq (by ring))
  rw [mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [add_mul]
  exact add_le_add h9 h8

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
