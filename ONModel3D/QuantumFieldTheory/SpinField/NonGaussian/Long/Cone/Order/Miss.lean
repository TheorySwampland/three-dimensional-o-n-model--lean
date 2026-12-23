module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Vanish

/-! The mean time around the terminal site. Up to its distance from the constant α, the extra clock gives one mark at every place of the list, and the last place is separated from the others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

/-- All places before some element of the list. -/
def inner {K : Type*} : List K → List (List K × List K)
  | [] => []
  | a :: l => ([],a :: l) :: (inner l).map fun p => (a :: p.1,p.2)

theorem inner_spec {K : Type*} : ∀ (l : List K), ∀ p ∈ inner l, p.1 ++ p.2 = l ∧ p.2 ≠ []
  | [],_,h => absurd h List.not_mem_nil
  | a :: l,p,h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl,List.cons_ne_nil _ _⟩
    · obtain ⟨p',hp,rfl⟩ := List.mem_map.mp h
      have := inner_spec l p' hp
      exact ⟨congrArg (a :: ·) this.1,this.2⟩

/-- The insertions split into the last one and those before some element. -/
theorem sum_insert {K : Type*} (F : List K → ℝ≥0∞) (φ : K) (l : List K) :
    ((List.permutations'Aux φ l).map F).sum =
      ((inner l).map fun p => F (p.1 ++ φ :: p.2)).sum + F (l ++ [φ]) := by
  induction l generalizing F with
  | nil => simp [inner]
  | cons a l ih =>
    simp only [List.permutations'Aux,List.map_cons,List.map_map,List.sum_cons,inner]
    rw [show F ∘ List.cons a = fun m => F (a :: m) from rfl,ih fun m => F (a :: m)]
    simp only [List.nil_append,List.cons_append,add_assoc]
    rfl

/-- The distance of two extended nonnegative numbers. -/
def gap (a b : ℝ≥0∞) : ℝ≥0∞ := (a-b) + (b-a)

variable {a b c α θ : ℝ≥0∞}

theorem le_gap_left (a b : ℝ≥0∞) : a ≤ b + gap a b :=
  le_add_tsub.trans (add_le_add_right le_self_add _)

theorem le_gap_right (a b : ℝ≥0∞) : b ≤ a + gap a b :=
  le_add_tsub.trans (add_le_add_right le_add_self _)

theorem gap_le (a b : ℝ≥0∞) : gap a b ≤ a + b := add_le_add tsub_le_self tsub_le_self

theorem gap_drop (a b c : ℝ≥0∞) : gap a b ≤ gap (a+c) b + c := by
  refine (add_le_add (tsub_le_tsub_right le_self_add b) (tsub_le_iff_right.mpr ?_)).trans
    (add_assoc (a+c-b) (b-(a+c)) c).ge
  exact (le_tsub_add (a := a+c) (b := b)).trans_eq (by ring)

theorem gap_grow (a b c : ℝ≥0∞) : gap (a+c) b ≤ gap a b + c := by
  refine (add_le_add (tsub_le_iff_right.mpr ?_) (tsub_le_tsub_left le_self_add b)).trans
    (add_right_comm (a-b) c (b-a)).le
  exact (add_le_add_left (le_tsub_add (a := b) (b := a)) c).trans_eq (by ring)

theorem measurable_gap {X : Type*} [MeasurableSpace X] {F : X → ℝ≥0∞} (hF : Measurable F)
    (α : ℝ≥0∞) : Measurable fun x => gap (F x) α :=
  (hF.sub measurable_const).add (measurable_const.sub hF)

theorem final_end {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    {σ : I → ℝ≥0∞} {q : I → ℝ} {l : List (I → ℝ≥0∞)} {X : Reading I} (hX : Measurable X)
    (τ : I → ℝ≥0∞) : final g σ l τ X q = ∑ b, τ b * final g σ l (Pi.single b 1) X q := by
  rw [final_reverse g hX,final_start]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [final_reverse g hX,List.reverse_reverse]

namespace Medium
variable (M : Medium) {σ : M.I → ℝ≥0∞} {L : List (M.I → ℝ≥0∞)} {Ψ h : Space → ℝ}

/-- The clock around the terminal site b. -/
def watch (Ψ : Space → ℝ) (b : M.I) (r : M.I → ℝ) : ℝ≥0∞ := lag (M.tag Ψ b) M.q r

/-- The distance of the time around the terminal site from α, along the marked chains. -/
def miss (σ : M.I → ℝ≥0∞) (L : List (M.I → ℝ≥0∞)) (Ψ h : Space → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ b, M.raw h b * final M.graph σ L (Pi.single b 1) (fun r => gap (M.watch Ψ b r) α) M.q

/-- The mean square of the same distance on the unmarked paths. -/
def spread (σ : M.I → ℝ≥0∞) (Ψ h : Space → ℝ) (α : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ b, M.raw h b * final M.graph σ [] (Pi.single b 1)
    (fun r => gap (M.watch Ψ b r) α * gap (M.watch Ψ b r) α) M.q

theorem measurable_watch (Ψ : Space → ℝ) (b : M.I) : Measurable (M.watch Ψ b) :=
  measurable_lag _ _

theorem watch_total (Ψ h : Space → ℝ) :
    ∑ b, M.raw h b * final M.graph σ L (Pi.single b 1) (M.watch Ψ b) M.q =
      ((inner L).map fun p => M.pin σ p.1 Ψ p.2 h).sum + M.pin σ L Ψ [] h := by
  have hone (b : M.I) : final M.graph σ L (Pi.single b 1) (M.watch Ψ b) M.q =
      ((inner L).map fun p => load M.graph σ (p.1 ++ M.tag Ψ b :: p.2) (Pi.single b 1) M.q).sum +
        load M.graph σ (L ++ [M.tag Ψ b]) (Pi.single b 1) M.q := by
    have h := final_lag M.graph (σ := σ) (τ := Pi.single b 1) (l := L) M.nonneg (M.tag Ψ b)
      (X := fun _ => 1) measurable_const
    simp only [mul_one,final_one _ M.nonneg] at h
    exact h.trans (sum_insert _ _ _)
  simp only [hone,mul_add,Finset.sum_add_distrib]
  congr 1
  have hs : ∀ R : List (List (M.I → ℝ≥0∞) × List (M.I → ℝ≥0∞)),
      ∑ b, M.raw h b * (R.map fun p =>
        load M.graph σ (p.1 ++ M.tag Ψ b :: p.2) (Pi.single b 1) M.q).sum =
      (R.map fun p => M.pin σ p.1 Ψ p.2 h).sum := by
    intro R
    induction R with
    | nil => simp
    | cons p R ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]
      rfl
  exact hs _

/-- The two sides of the insertion identity with the constant α. -/
theorem balance (Ψ h : Space → ℝ) (α : ℝ≥0∞) :
    α * M.tell σ L h ≤ ((inner L).map fun p => M.pin σ p.1 Ψ p.2 h).sum + M.pin σ L Ψ [] h +
        M.miss σ L Ψ h α ∧
      ((inner L).map fun p => M.pin σ p.1 Ψ p.2 h).sum + M.pin σ L Ψ [] h ≤
        α * M.tell σ L h + M.miss σ L Ψ h α := by
  have hL : α * M.tell σ L h = ∑ b, M.raw h b *
      final M.graph σ L (Pi.single b 1) (fun _ => α) M.q := by
    rw [tell,load_end,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := final_scale M.graph (σ := σ) (τ := Pi.single b 1) (l := L) (q := M.q)
      (X := fun _ => 1) measurable_const α
    simp only [mul_one,final_one _ M.nonneg] at h
    rw [h,mul_left_comm]
  have hw (b : M.I) := M.measurable_watch Ψ b
  rw [← M.watch_total,hL,miss,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_add,← final_add _ (hw b)]
    exact mul_le_mul_right (final_mono _ M.nonneg fun r _ _ => le_gap_right _ _) _
  · refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_add,← final_add _ measurable_const]
    exact mul_le_mul_right (final_mono _ M.nonneg fun r _ _ => le_gap_left _ _) _

/-- The distance along marked chains is paid by its mean square and the products of the clocks. -/
theorem miss_split (Ψ h : Space → ℝ) (α : ℝ≥0∞) (h₀ : θ ≠ 0) (h₁ : θ ≠ ⊤) :
    M.miss σ L Ψ h α ≤ θ * final M.graph σ [] (M.raw h) (tally (L ++ L) M.q) M.q +
      θ⁻¹ * M.spread σ Ψ h α := by
  rw [final_end _ (measurable_tally _ _),spread,miss,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_left_comm θ,mul_left_comm θ⁻¹,← mul_add]
  exact mul_le_mul_right (final_split _ M.nonneg L (measurable_gap (M.measurable_watch Ψ b) α) h₀ h₁) _

end Medium

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
