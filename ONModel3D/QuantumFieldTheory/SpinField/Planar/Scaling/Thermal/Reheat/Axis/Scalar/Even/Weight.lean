module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Cartesian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Cost.Difference
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear

/-! All Cartesian even words have a quadratic crossed-cost estimate.
The bound is uniform in the labels. It uses no same-side diagonal
terms, so the labels can be contracted to distinct points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Collision
open FirstZero (Label table)
open Crossing.Unitarity.Word (Source)

variable {m n : ℕ} {μ : FieldLaw 2} {f : Fin n → Label} {g : Fin m → Label} {C u : ℝ}

structure Cap (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label) (C u : ℝ) : Prop where
  inside : ∀ i j, i ≠ j → u * u * (table μ [f i] [f j]).re ≤ C
  outside : ∀ i j, i ≠ j → (table μ [g i] [g j]).re ≤ C
  forward : ∀ i j, (table μ [f i] [g j]).re ≤ C
  backward : ∀ i j, (table μ [g i] [f j]).re ≤ C

private def unit (n m : ℕ) (u : ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => u) (fun _ => 1)

private def entry (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label) (u : ℝ) :=
  Crossing.Unitarity.Word.weighted μ (Sum.elim f g) (unit n m u)

private theorem apart (s : Fin n → Bool) (b : Bool) {i j : Fin n}
    (hi : i ∈ slots s b) (hj : j ∈ slots s (!b)) : i ≠ j := by
  intro he
  subst j
  have hh := ((mem_slots s b i).mp hi).symm.trans ((mem_slots s (!b) i).mp hj)
  cases b <;> contradiction

private theorem Cap.cost (h : Cap μ f g C u) (hu : 0 < u)
    (s : Fin n → Bool) (t : Fin m → Bool) (a b : Bool) :
    PairBound (entry μ f g u) C u (slots s a) (slots s (!a)) (slots t b) (slots t (!b)) := by
  have v (x y : Fin n ⊕ Fin m) : (entry μ f g u [x] [y]).re =
      unit n m u x * unit n m u y * (table μ [Sum.elim f g x] [Sum.elim f g y]).re := by
    simp [entry,Crossing.Unitarity.Word.weighted,Stable.scaled]
  constructor
  · intro i hi j hj
    rw [v]
    exact h.inside _ _ (apart s a hi hj)
  · intro i hi j hj
    rw [v]
    simpa only [unit,Sum.elim_inr,one_mul] using h.outside i j (apart t b hi hj)
  · intro i _ j _
    rw [v]
    simp only [unit,Sum.elim_inl,Sum.elim_inr,mul_one]
    exact (mul_le_mul_of_nonneg_left (h.forward _ _) hu.le).trans_eq (mul_comm ..)
  · intro i _ j _
    rw [v]
    simp only [unit,Sum.elim_inl,Sum.elim_inr,one_mul]
    exact (mul_le_mul_of_nonneg_left (h.backward _ _) hu.le).trans_eq (mul_comm ..)

private theorem entry_value (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label) (u : ℝ)
    (p q : List (Fin n)) (a b : List (Fin m)) :
    (entry μ f g u (p.map Sum.inl ++ a.map Sum.inr) (q.map Sum.inl ++ b.map Sum.inr)).re =
      u^(p.length+q.length) * (table μ (p.map f ++ a.map g) (q.map f ++ b.map g)).re := by
  simp only [entry,Crossing.Unitarity.Word.weighted,Stable.scaled,List.map_append,
    List.map_map,List.prod_append,unit,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    List.map_const',List.prod_replicate,one_pow,mul_one,pow_add,Complex.re_ofReal_mul]

private theorem flip (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label)
    (s : Fin n → Bool) (t : Fin m → Bool) (b : Bool) :
    signed μ f g s t true = signed μ f g s t b := by
  cases b
  · have he (P N) : (table μ P N).re = (table μ N P).re := moment_re_comm μ _ _
    unfold signed
    dsimp only [Bool.not_false,Bool.not_true]
    rw [he (_ ++ _) (_ ++ _),he ((slots s true).map f),he ((slots t true).map g)]
    rfl
  rfl

theorem signed_bound (h : Source μ) (s : Fin n → Bool) (t : Fin m → Bool) (hc : 0 ≤ C)
    (hn : _root_.Even n) :
    ∃ A ≥ (0:ℝ), ∀ (f : Fin n → Label) (g : Fin m → Label) (u : ℝ),
      0 < u → u ≤ 1 → Cap μ f g C u → |u^n * signed μ f g s t true| ≤ A * u^2 := by
  obtain ⟨b,hb⟩ : ∃ b, (slots s b).length ≤ (slots s (!b)).length := by
    rcases le_total (slots s true).length (slots s false).length with e|e
    · exact ⟨true,e⟩
    exact ⟨false,e⟩
  have he : _root_.Even ((slots s (!b)).length+(slots s b).length) := by
    rwa [add_comm,slot_sum]
  obtain ⟨A,hA,ha⟩ := difference _ _ (slots t b) (slots t (!b)) hc hb he
  refine ⟨A,hA,fun f g u hu hu' H => ?_⟩
  have hw : 0 ≤ unit n m u := by
    rintro (i|j)
    · exact hu.le
    exact zero_le_one
  have hb' : PairBound (entry μ f g u) C u (slots s b) (slots s (!b))
      (slots t (!b)) (slots t b) := by simpa only [Bool.not_not] using H.cost hu s t b (!b)
  have hd := ha (entry μ f g u) u hu hu'
    (h.result (Sum.elim f g) hw) (H.cost hu s t b b) hb'
    (fun p q a d had => h.bound (Sum.elim f g) hw _ _ _ _ (by
      simpa only [List.length_map] using had))
  have hi := entry_value μ f g u (slots s b) (slots s (!b)) [] []
  have ho := entry_value μ f g u [] [] (slots t b) (slots t (!b))
  simp only [List.map_nil,List.nil_append,List.append_nil,List.length_nil,
    zero_add,pow_zero,one_mul,slot_sum] at hi ho
  rw [entry_value,slot_sum,hi,ho,mul_assoc,← mul_sub] at hd
  rw [flip μ f g s t b]
  exact hd

theorem mixed_bound (h : Source μ) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hc : 0 ≤ C) (hn : _root_.Even n) :
    ∃ B : ℝ, ∀ (f : Fin n → Label) (g : Fin m → Label) (u : ℝ),
      0 < u → u ≤ 1 → Cap μ f g C u → |u^n * mixed μ f g l k| ≤ B * u^2 := by
  choose A _ ha using fun (s : Fin n → Bool) (t : Fin m → Bool) => signed_bound h s t hc hn
  refine ⟨∑ s, ∑ t, |(coef l s * coef k t).re| * A s t, fun f g u hu hu' H => ?_⟩
  rw [expansion h.regular,Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [Finset.mul_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [mul_left_comm,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha s t f g u hu hu' H) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
