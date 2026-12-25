module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Size

/-! The size of a word which consists of a few pieces with small windows in front of a fixed
clear word, in terms of the distances and the masses of the windows. The constant does
not depend on the windows, item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L : ℕ} {f : Space → ℝ} {V : List Piece} {ρ : ℝ}

/-- The mass of a sampled window in a ball. -/
theorem weight_ball {c : Space} {K r : ℝ} (hf : tsupport f ⊆ closedBall c r) (hK : ∀ x, |f x| ≤ K)
    (hr : 0 < r) (hR : 1 ≤ r * R) (s : Bool) :
    ((Piece.wave s L f).atom R).weight ≤ 27 * r ^ 3 * K := by
  have hR' : (0:ℝ) < R := by
    by_contra h
    have : (R:ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this,mul_zero] at hR
    linarith
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  let S : Finset Site := Fintype.piFinset fun l =>
    Finset.Icc ⌈(c l - r) * R⌉ ⌊(c l + r) * R⌋
  have hS : (S.card : ℝ) ≤ 27 * r ^ 3 * R ^ 3 := by
    have h1 (l : Fin 3) : ((Finset.Icc ⌈(c l - r) * R⌉ ⌊(c l + r) * R⌋).card : ℝ) ≤ 3 * (r * R) := by
      rw [Int.card_Icc]
      have h2 := Int.le_ceil ((c l - r) * R)
      have h3 := Int.floor_le ((c l + r) * R)
      rcases le_total 0 (⌊(c l + r) * R⌋ + 1 - ⌈(c l - r) * R⌉) with h4 | h4
      · have h5 : (((⌊(c l + r) * R⌋ + 1 - ⌈(c l - r) * R⌉).toNat : ℤ) : ℝ) =
            ((⌊(c l + r) * R⌋ + 1 - ⌈(c l - r) * R⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h4]
        rw [← Int.cast_natCast,h5]
        push_cast
        linarith
      · rw [Int.toNat_of_nonpos h4]
        push_cast
        positivity
    rw [Fintype.card_piFinset]
    push_cast
    refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun l _ => Nat.cast_nonneg _)
      fun l _ => h1 l).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
  rw [Piece.atom,Atom.weight,Finsupp.sum_of_support_subset (s := S)]
  · calc _ ≤ ∑ x ∈ S, K / (R:ℝ) ^ 3 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [sample_apply]
          split_ifs
          · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < R ^ 3)]
            gcongr
            exact hK _
          · rw [abs_zero]
            positivity
      _ = S.card * (K / (R:ℝ) ^ 3) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 27 * r ^ 3 * R ^ 3 * (K / (R:ℝ) ^ 3) := by gcongr
      _ = _ := by field_simp
  · intro x hx
    have h1 := hf (sample_support hx).2
    rw [mem_closedBall,dist_eq_norm] at h1
    refine Fintype.mem_piFinset.mpr fun l => ?_
    have h2 := (Tensor.abs_apply_le (point R x - c) l).trans h1
    have h3 : (point R x - c) l = (x l : ℝ) / R - c l := rfl
    rw [h3,abs_le] at h2
    have h4 : (x l : ℝ) / R * R = x l := by field_simp
    rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
    constructor
    · rw [← h4]
      gcongr
      linarith
    · rw [← h4]
      gcongr
      linarith
  · simp

/-- Regions at a distance are read at sites at a distance. -/
theorem sites_dist {a b : Piece} {t : ℝ} (ht : 0 < t) (hR : 8 / t ≤ R)
    (h : ∀ p ∈ a.region, ∀ q ∈ b.region, t ≤ ‖p - q‖) :
    ∀ x ∈ (a.atom R).region, ∀ y ∈ (b.atom R).region, t / 4 * R ≤ dist x y := by
  intro x hx y hy
  have hR' : (0:ℝ) < R := (by positivity : 0 < 8 / t).trans_le hR
  have hR1 : 0 < R := by exact_mod_cast hR'
  obtain ⟨p,hp,h3⟩ := region_near hR1 hx
  obtain ⟨q,hq,h4⟩ := region_near hR1 hy
  have h5 := h p hp q hq
  have h6 := norm_point_sub hR1 x y
  have h7 : ‖p - q‖ ≤ ‖point R x - p‖ + ‖point R x - point R y‖ + ‖point R y - q‖ := by
    calc ‖p - q‖ = ‖-(point R x - p) + (point R x - point R y) + (point R y - q)‖ := by
          congr 1
          abel
      _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg])
  have h8 : 4 / (R:ℝ) ≤ t / 2 := by
    rw [div_le_iff₀ hR']
    rw [div_le_iff₀ ht] at hR
    linarith
  have h9 : t / 2 ≤ ‖point R x - point R y‖ := by
    have h10 : (2:ℝ) / R + 2 / R = 4 / R := by ring
    linarith
  nlinarith

def Piece.isDouble : Piece → Bool
  | .pole _ _ => true
  | .spot _ _ => false
  | .wave _ _ _ => false

theorem Piece.isDouble_atom (a : Piece) (R : ℕ) : (a.atom R).isDouble = a.isDouble := by
  cases a <;> rfl

theorem rate_scale (hρ : 0 ≤ ρ) (b : Bool) {t : ℝ} (ht : 0 < t) :
    rate ρ b (t / 4) ≤ 4 ^ (ρ + 1) * rate ρ b t := by
  have h4 : (1:ℝ) ≤ 4 := by norm_num
  cases b with
  | true =>
    simp only [rate,ite_true]
    have h1 : min t 1 / 4 ≤ min (t / 4) 1 :=
      le_min (by gcongr; exact min_le_left _ _) (by linarith [min_le_right t 1])
    have h2 : 0 < min t 1 := lt_min ht one_pos
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)).trans ?_
    rw [Real.div_rpow h2.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),div_inv_eq_mul,
      mul_comm]
    gcongr
    linarith
  | false =>
    simp only [rate,Bool.false_eq_true,ite_false]
    rw [Real.div_rpow ht.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),div_inv_eq_mul,
      mul_comm]
    gcongr
    linarith

/-- The size of a word with a few pieces in front of a fixed clear word. -/
theorem size_append (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hr : Regular i j ν) (hρ : 1 < ρ) (hV : Clear V) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin n → Piece) (t w : Fin n → ℝ), (∀ k, 0 < t k) →
      (∀ k l, k ≠ l → ∀ p ∈ (a k).region, ∀ q ∈ (a l).region, t k ≤ ‖p - q‖) →
      (∀ k, ∀ b ∈ V, ∀ p ∈ (a k).region, ∀ q ∈ b.region, t k ≤ ‖p - q‖ ∧ δ ≤ ‖p - q‖) →
      (∀ k, ∀ᶠ R : ℕ in atTop, ((a k).atom R).weight ≤ w k) →
        ∀ᶠ R in atTop, |read i j ν (List.ofFn a ++ V) R| ≤
          C * ∏ k, (w k * rate ρ (a k).isDouble (t k)) := by
  obtain ⟨C,hC,h1⟩ := size h hij hf hr hρ (n + V.length)
  obtain ⟨η,D,B,hη,h2⟩ := hV.spread
  set θ := min η (δ / 4)
  have hθ : 0 < θ := by positivity
  let b := max B 1
  let u := ∏ k : Fin V.length, (b * rate ρ (V.get k).isDouble θ)
  have hu : 0 < u := Finset.prod_pos fun k _ => mul_pos (by positivity) (rate_pos _ _ hθ)
  refine ⟨C * (4 ^ (ρ + 1)) ^ n * u,by positivity,fun a t w ht h3 h4 h5 => ?_⟩
  let t' : Fin (n + V.length) → ℝ := Fin.append (fun k => t k / 4) fun _ => θ
  have ht' : ∀ k, 0 < t' k := by
    intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [t',Fin.append_left]
      linarith [ht k]
    · simpa only [t',Fin.append_right] using hθ
  have h6 (x : ℝ) : ∀ᶠ R : ℕ in atTop, x ≤ R := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [h1 t' ht',h2,eventually_all.mpr h5,eventually_all.mpr fun k => h6 (8 / t k),
    h6 (8 / δ)] with R g1 g2 g3 g4 g5
  have g6 := g1 (Fin.append (fun k => (a k).atom R) fun k => (V.get k).atom R) (by
    intro k l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · intro hkl
      simp only [t',Fin.append_left]
      exact sites_dist (ht k) (g4 k) (h3 k l fun h => hkl (h ▸ rfl))
    · intro _
      simp only [t',Fin.append_left,Fin.append_right]
      exact sites_dist (ht k) (g4 k) fun p hp q hq => (h4 k _ (List.get_mem V l) p hp q hq).1
    · intro _ x hx y hy
      simp only [t',Fin.append_left,Fin.append_right] at hx hy ⊢
      rw [dist_comm]
      refine le_trans ?_ (sites_dist hδ g5 (fun p hp q hq =>
        (h4 l _ (List.get_mem V k) p hp q hq).2) y hy x hx)
      gcongr
      exact min_le_right _ _
    · intro hkl x hx y hy
      simp only [t',Fin.append_right] at hx hy ⊢
      have hw := List.pairwise_iff_get.mp (List.pairwise_map.mp g2.apart)
      have hθη : θ * R ≤ η * R := by
        gcongr
        exact min_le_left _ _
      rcases lt_or_gt_of_ne (fun h : k = l => hkl (h ▸ rfl)) with h7 | h7
      · exact hθη.trans (hw k l h7 x hx y hy)
      · rw [dist_comm]
        exact hθη.trans (hw l k h7 y hy x hx))
  have g7 : List.ofFn (Fin.append (fun k => (a k).atom R) fun k => (V.get k).atom R) =
      (List.ofFn a ++ V).map (Piece.atom R) := by
    rw [List.ofFn_fin_append,List.map_append,List.map_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get V,List.map_ofFn]
    rfl
  rw [g7] at g6
  refine g6.trans ?_
  rw [Fin.prod_univ_add]
  simp only [t',Fin.append_left,Fin.append_right,Piece.isDouble_atom]
  have g8 : ∏ k, (((a k).atom R).weight * rate ρ (a k).isDouble (t k / 4)) ≤
      (4 ^ (ρ + 1)) ^ n * ∏ k, (w k * rate ρ (a k).isDouble (t k)) := by
    refine (Finset.prod_le_prod₀ (fun k _ => mul_nonneg (Atom.weight_nonneg _)
      (rate_pos _ _ (by linarith [ht k])).le) fun k _ => mul_le_mul (g3 k)
        (rate_scale (by linarith) _ (ht k)) (rate_pos _ _ (by linarith [ht k])).le
          ((Atom.weight_nonneg _).trans (g3 k))).trans_eq ?_
    simp only [mul_left_comm _ ((4:ℝ) ^ (ρ + 1))]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have g9 : ∏ k : Fin V.length, (((V.get k).atom R).weight * rate ρ (V.get k).isDouble θ) ≤ u :=
    Finset.prod_le_prod₀ (fun k _ => mul_nonneg (Atom.weight_nonneg _) (rate_pos _ _ hθ).le)
      fun k _ => mul_le_mul_of_nonneg_right ((g2.bounded _
        (List.mem_map_of_mem (List.get_mem V k))).1.trans (le_max_left _ _)) (rate_pos _ _ hθ).le
  have g10 : 0 ≤ ∏ k, (((a k).atom R).weight * rate ρ (a k).isDouble (t k / 4)) :=
    Finset.prod_nonneg fun k _ => mul_nonneg (Atom.weight_nonneg _)
      (rate_pos _ _ (by linarith [ht k])).le
  calc _ ≤ C * ((4 ^ (ρ + 1)) ^ n * (∏ k, (w k * rate ρ (a k).isDouble (t k))) * u) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul g8 g9 (Finset.prod_nonneg fun k _ =>
          mul_nonneg (Atom.weight_nonneg _) (rate_pos _ _ hθ).le) (g10.trans g8)) hC.le
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
