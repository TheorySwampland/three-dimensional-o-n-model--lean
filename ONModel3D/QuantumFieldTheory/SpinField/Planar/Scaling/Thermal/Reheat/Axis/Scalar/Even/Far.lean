module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Weight

/-! Two words with bounded internal pair weights and small crossed
weights have a quadratically small connected reading when the first
word has even length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Collision
open FirstZero (Label table)
open Crossing.Unitarity.Word (Source)

variable {m n : ℕ} {μ : FieldLaw 2} {f : Fin n → Label} {g : Fin m → Label} {C u : ℝ}

structure Far (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label) (C u : ℝ) : Prop where
  inside : ∀ i j, i ≠ j → (table μ [f i] [f j]).re ≤ C
  outside : ∀ i j, i ≠ j → (table μ [g i] [g j]).re ≤ C
  forward : ∀ i j, (table μ [f i] [g j]).re ≤ C*u
  backward : ∀ i j, (table μ [g i] [f j]).re ≤ C*u

private theorem entry_one (μ : FieldLaw 2) (f : Fin n → Label) (g : Fin m → Label)
    (p q : List (Fin n ⊕ Fin m)) :
    entry μ f g 1 p q = table μ (p.map (Sum.elim f g)) (q.map (Sum.elim f g)) := by
  have hunit : unit n m 1 = fun _ => 1 := by
    funext x
    cases x <;> rfl
  simp [entry, Crossing.Unitarity.Word.weighted, Stable.scaled, hunit]

private theorem Far.cost (h : Far μ f g C u) (s : Fin n → Bool) (t : Fin m → Bool) (a b : Bool) :
    PairBound (entry μ f g 1) C u (slots s a) (slots s (!a)) (slots t b) (slots t (!b)) := by
  constructor
  · intro i hi j hj
    simpa only [entry_one, List.map_cons, List.map_nil, Sum.elim_inl] using
      h.inside i j (apart s a hi hj)
  · intro i hi j hj
    simpa only [entry_one, List.map_cons, List.map_nil, Sum.elim_inr] using
      h.outside i j (apart t b hi hj)
  · intro i _ j _
    simpa only [entry_one, List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr] using
      h.forward i j
  · intro i _ j _
    simpa only [entry_one, List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr] using
      h.backward i j

private theorem signed_far (h : Source μ) (s : Fin n → Bool) (t : Fin m → Bool)
    (hc : 0 ≤ C) (hn : _root_.Even n) :
    ∃ A ≥ (0:ℝ), ∀ (f : Fin n → Label) (g : Fin m → Label) (u : ℝ),
      0 < u → u ≤ 1 → Far μ f g C u → |signed μ f g s t true| ≤ A*u^2 := by
  obtain ⟨b,hb⟩ : ∃ b, (slots s b).length ≤ (slots s (!b)).length := by
    rcases le_total (slots s true).length (slots s false).length with e|e
    · exact ⟨true,e⟩
    exact ⟨false,e⟩
  have he : _root_.Even ((slots s (!b)).length+(slots s b).length) := by
    rwa [add_comm,slot_sum]
  obtain ⟨A,hA,ha⟩ := difference _ _ (slots t b) (slots t (!b)) hc hb he
  refine ⟨A,hA,fun f g u hu hu' H => ?_⟩
  have hw : 0 ≤ unit n m 1 := by
    rintro (i|j) <;> exact zero_le_one
  have hb' : PairBound (entry μ f g 1) C u (slots s b) (slots s (!b))
      (slots t (!b)) (slots t b) := by
    simpa only [Bool.not_not] using H.cost s t b (!b)
  have hd := ha (entry μ f g 1) u hu hu' (h.result (Sum.elim f g) hw)
    (H.cost s t b b) hb' (fun p q a d had => h.bound (Sum.elim f g) hw _ _ _ _ (by
      simpa only [List.length_map] using had))
  rw [flip μ f g s t b]
  simpa only [entry_one, List.map_append, List.map_map, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, signed] using hd

theorem mixed_far (h : Source μ) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hc : 0 ≤ C) (hn : _root_.Even n) :
    ∃ B ≥ (0:ℝ), ∀ (f : Fin n → Label) (g : Fin m → Label) (u : ℝ),
      0 < u → u ≤ 1 → Far μ f g C u → |mixed μ f g l k| ≤ B*u^2 := by
  choose A hA ha using fun (s : Fin n → Bool) (t : Fin m → Bool) => signed_far h s t hc hn
  refine ⟨∑ s, ∑ t, |(coef l s * coef k t).re| * A s t, ?_, ?_⟩
  · exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (abs_nonneg _) (hA s t)
  intro f g u hu hu' H
  rw [expansion h.regular, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha s t f g u hu hu' H) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
