module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Narrow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Pair

/-! Tables with two close coordinate projections carry little mass. This includes collisions
at the same site and controls the part outside `Circle.Loose`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {n R L : ℕ} {κ : ℝ} {V : Type}

/-- Two of the marks have close projections on at least one coordinate axis. -/
def Crowded (κ : ℝ) (R : ℕ) (x : V → Site) : Prop :=
  ∃ k l : V, k ≠ l ∧ ∃ a : Fin 3, |(x k a : ℝ) - x l a| ≤ κ * R

theorem crowded_mono {κ' : ℝ} (h : κ ≤ κ') {x : V → Site} (hx : Crowded κ R x) :
    Crowded κ' R x := by
  obtain ⟨k, l, hkl, a, ha⟩ := hx
  exact ⟨k, l, hkl, a, ha.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩

theorem band_cover {W : ℕ} (hW : 0 < W) (hκ : κ * R ≤ W)
    (X : Finset (Fin n → Site)) (B : Finset Site) (hX : ∀ x ∈ X, ∀ k, x k ∈ B)
    {F : (Fin n → Site) → ℝ} (hF : ∀ x, 0 ≤ F x) :
    (∑ x ∈ X with Crowded κ R x, F x) ≤
      ∑ p : Fin n × Fin n × Fin 3 with p.1 ≠ p.2.1, ∑ t ∈ B.image (band p.2.2 W),
        ∑ x ∈ X, narrow p.2.2 W t (x p.1) * wide p.2.2 W t (x p.2.1) * F x := by
  let P : Finset (Fin n × Fin n × Fin 3) := univ.filter fun p => p.1 ≠ p.2.1
  let T (p : Fin n × Fin n × Fin 3) := B.image (band p.2.2 W)
  let cost (x : Fin n → Site) (p : Fin n × Fin n × Fin 3) (t : ℤ) :=
    narrow p.2.2 W t (x p.1) * wide p.2.2 W t (x p.2.1) * F x
  have hp (x p t) : 0 ≤ cost x p t := by
    unfold cost narrow wide
    split_ifs <;> simp [hF]
  have he : (∑ p ∈ P, ∑ t ∈ T p, ∑ x ∈ X, cost x p t) =
      ∑ x ∈ X, ∑ p ∈ P, ∑ t ∈ T p, cost x p t := by
    rw [sum_comm (s := X)]
    exact sum_congr rfl fun p _ => sum_comm
  refine le_trans ?_ he.ge
  rw [sum_filter]
  refine sum_le_sum fun x hx => ?_
  have hn (p) (_ : p ∈ P) : 0 ≤ ∑ t ∈ T p, cost x p t := sum_nonneg fun t _ => hp _ _ _
  split_ifs with h
  · obtain ⟨k, l, hkl, a, ha⟩ := h
    let p := (k, l, a)
    have hP : p ∈ P := mem_filter.mpr ⟨mem_univ _, hkl⟩
    have hT : band a W (x k) ∈ T p := mem_image_of_mem _ (hX x hx k)
    refine le_trans ?_ (single_le_sum hn hP)
    refine le_trans ?_ (single_le_sum (fun t _ => hp x p t) hT)
    change F x ≤ narrow a W (band a W (x k)) (x k) * wide a W (band a W (x k)) (x l) * F x
    rw [wide_of_near hW (ha.trans hκ), narrow, ite_eq_left rfl, one_mul, one_mul]
  · exact sum_nonneg hn

theorem word_slice (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hF : Chain.IsFree i j ν)
    (L n : ℕ) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ R : ℕ in atTop, ∀ f : Fin n → Fin N → ℝ,
      (∀ l, ∑ t ∈ univ.erase i, f l t ^ 2 = 1) →
      (∑ x ∈ tables L R (Fin n) with Crowded κ R x, (1 / (R : ℝ) ^ 3) ^ n *
        Circle.word i j ν R f x univ univ) ≤ ε := by
  let P : Finset (Fin n × Fin n × Fin 3) := univ.filter fun p => p.1 ≠ p.2.1
  let d := ε / (P.card + 1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨η, hη, hpair⟩ := product_pair_small (ι := ℤ) (Chain.moment h hij hF) L n hd
  obtain ⟨κ, hk, hband⟩ := narrow_small h hij hF L hL hη
  refine ⟨κ, hk, ?_⟩
  filter_upwards [hpair, hband] with R hR h1 f hf
  obtain ⟨W, hW, hW', h2⟩ := h1
  refine (band_cover hW hW' _ (box (L * R)) (fun _ hx => Fintype.mem_piFinset.mp hx)
    (fun x => mul_nonneg (by positivity)
      (word_nonneg h hij (fun t => (hf t).le) ((Growth.profile h hij).double_pos R).le _ _ _))).trans ?_
  refine (sum_le_card_nsmul _ _ d fun p hp => hR f hf p.1 p.2.1 (mem_filter.mp hp).2 _
    (narrow p.2.2 W) (wide p.2.2 W) (h2 _ _ (hf _)) (wide_sum _ _ _)).trans ?_
  change P.card • d ≤ ε
  rw [nsmul_eq_mul]
  unfold d
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
