module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Separation

/-! Independent bridge estimates for the cost of discarding a
single bad word or a visit near one of the other word's endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Filter Record.Contact
open scoped ENNReal Classical

variable {β T : ℝ} {N j : ℕ}

def one (hb : 0 ≤ β) (j : ℕ) (f : Leg N → ℕ) : ℝ≥0∞ :=
  ∑' u, (f u : ℝ≥0∞) * Record.Contact.weight hb j u

theorem one_le (hb : 0 ≤ β) {f : Leg N → ℕ} {C : Site → Site → ℝ}
    (hn : ∀ x ∈ box (2^j), ∀ y ∈ box (2^j), 0 ≤ C x y)
    (he : ∀ x ∈ box (2^j), ∀ y ∈ box (2^j),
      (∑' w : List ↥(box N), (f ((x,y),w) : ℝ≥0∞) * word hb N (x,y) w) ≤
        ENNReal.ofReal (C x y)) :
    one hb j f ≤ ENNReal.ofReal (∑ x ∈ box (2^j), ∑ y ∈ box (2^j), C x y) := by
  rw [one,tsum_prod',tsum_eq_sum (s := window j)]
  · rw [window,Finset.sum_product,
      ENNReal.ofReal_sum_of_nonneg (fun x hx => Finset.sum_nonneg (hn x hx))]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (hn x hx)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hm : (x,y) ∈ window j := Finset.mem_product.mpr ⟨hx,hy⟩
    simp only [Record.Contact.weight,ite_eq_left hm]
    exact he x hx y hy
  · intro e he
    simp [Record.Contact.weight,he]

theorem pair_swap (hb : 0 ≤ β) (j : ℕ) (f : Leg N → Leg N → ℕ) :
    pair hb j (fun u v => f v u) = pair hb j f := by
  rw [pair,pair,tsum_comm]
  exact tsum_congr fun u => tsum_congr fun v => by rw [mul_comm (Record.Contact.weight hb j v)]

theorem pair_row (hb : 0 ≤ β) (hT : 0 ≤ T) {f : Leg N → Leg N → ℕ}
    (h : ∀ u, u.1 ∈ window j → one hb j (f u) ≤ ENNReal.ofReal T) :
    (pair hb j f).toReal ≤ sumWeight hb j N * T := by
  have hh : pair hb j f ≤
      (∑' u : Leg N, Record.Contact.weight hb j u) * ENNReal.ofReal T := by
    rw [pair,← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun u => ?_
    by_cases hu : u.1 ∈ window j
    · refine le_trans ?_ (mul_le_mul_right (h u hu) (Record.Contact.weight hb j u))
      rw [one,← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun v => le_of_eq (mul_left_comm ..)
    · simp [Record.Contact.weight,hu]
  have hfin := ENNReal.mul_ne_top (weight_finite hb N j) (ENNReal.ofReal_ne_top (r := T))
  exact (ENNReal.toReal_mono hfin hh).trans_eq (by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hT]
    rfl)

theorem pair_add (hb : 0 ≤ β) (j : ℕ) {f g : Leg N → Leg N → ℕ}
    (hf : Bounded f) (hg : Bounded g) :
    (pair hb j (fun u v => f u v + g u v)).toReal =
      (pair hb j f).toReal + (pair hb j g).toReal := by
  rw [← ENNReal.toReal_add (pair_finite hb j hf) (pair_finite hb j hg)]
  simp only [pair,Nat.cast_add,add_mul,tsum_add]

theorem pair_restrict (hb : 0 ≤ β) {f g : Leg N → Leg N → ℕ}
    (hg : Bounded g) (h : ∀ u v, u.1 ∈ window j → v.1 ∈ window j → f u v ≤ g u v) :
    (pair hb j f).toReal ≤ (pair hb j g).toReal := by
  apply ENNReal.toReal_mono (pair_finite hb j hg)
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
  by_cases hu : u.1 ∈ window j
  · by_cases hv : v.1 ∈ window j
    · exact mul_le_mul_left (Nat.cast_le.mpr (h u v hu hv)) _
    · simp [Record.Contact.weight,hv]
  · simp [Record.Contact.weight,hu]

def leaves (R : ℕ) (u : Leg N) : ℕ :=
  if ∀ x ∈ u.2, x.val ∈ box R then 0 else 1

def touches (t : ℕ) (z : Site) (u : Leg N) : ℕ :=
  if ∃ x ∈ u.2, x.val - z ∈ box t then 1 else 0

theorem leaves_one (R : ℕ) (u : Leg N) : leaves R u ≤ 1 := by
  unfold leaves
  split <;> decide

theorem touches_one (t : ℕ) (z : Site) (u : Leg N) : touches t z u ≤ 1 := by
  unfold touches
  split <;> decide

def loss (R t : ℕ) (u v : Leg N) :=
  leaves R v + touches t u.1.1 v + touches t u.1.2 v

theorem loss_one (R t : ℕ) (u v : Leg N) : loss R t u v ≤ 3 :=
  Nat.add_le_add (Nat.add_le_add (leaves_one _ _) (touches_one _ _ _)) (touches_one _ _ _)

theorem loss_cost (hb : 0 ≤ β) (hT : 0 ≤ T) {R t : ℕ}
    (hfar : one hb j (leaves (N := N) R) ≤ ENNReal.ofReal T)
    (hnear : ∀ z ∈ box (2 ^ j), one hb j (touches (N := N) t z) ≤ ENNReal.ofReal T) :
    (pair hb j (loss (N := N) R t)).toReal ≤ sumWeight hb j N * (3 * T) := by
  refine pair_row hb (by positivity) fun u hu => ?_
  have h := Finset.mem_product.mp hu
  have he := add_le_add (add_le_add hfar (hnear _ h.1)) (hnear _ h.2)
  rw [← ENNReal.ofReal_add hT hT, ← ENNReal.ofReal_add (add_nonneg hT hT) hT,
    show T + T + T = 3*T by ring] at he
  simpa only [one,loss,Nat.cast_add,add_mul,tsum_add] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
end
