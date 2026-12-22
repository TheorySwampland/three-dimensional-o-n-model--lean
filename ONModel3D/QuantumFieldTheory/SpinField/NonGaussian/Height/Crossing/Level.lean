module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Screen

/-! A single level is charged to the prefix ending at the first crossing.
Both the first-hit word and the actual endpoint of the new bridge
are fixed by that prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing

open Bridge
open scoped ENNReal

variable {I : Type} {U t : ℝ} {f : I → ℝ} {P : List I → ℝ≥0∞} {T : Finset I}
    {a b : I} {p : List I} {j : I} {v : List I}

def band (f : I → ℝ) (t U : ℝ) (T : Finset I) :=
  T.filter fun j => t ≤ f j ∧ f j < t+U

def Peak (f : I → ℝ) (j : I) (w : List I) : Prop := j ∈ w ∧ ∀ z ∈ w, f z ≤ f j

theorem peak_of_first (h : t ≤ f j) (hp : ∀ x ∈ p, ¬ t ≤ f x) :
    Peak f j (p ++ [j]) := by
  refine ⟨by simp,fun z hz => ?_⟩
  rcases List.mem_append.mp hz with hx|hx
  · exact (lt_of_not_ge (hp _ hx)).le.trans h
  · rw [List.mem_singleton.mp hx]

variable {β : ℝ} {Λ : Finset Site} {hβ : 0 ≤ β} {a' b' : ↥Λ}
    {H : ℝ≥0∞} {F : ↥Λ → ℝ} {E : Finset ↥Λ} {B : List ↥Λ → ℝ≥0∞}

local notation "g" => freeGraph hβ Λ

/-- The selected input mass may be any restriction to paths staying
inside the desired spatial window. -/
theorem level (W : ↥Λ → List ↥Λ → ℝ≥0∞)
    (hB : ∀ w, B w ≤ ordinary g 1 a' b' w) (ha : F a' < t) (hb : t ≤ F b')
    (hstep : ∀ i j, (g).jump i j ≠ 0 → F j ≤ F i + U)
    (hwin : ∀ w, B w ≠ 0 → ∀ j ∈ w, t ≤ F j → ∀ i, F i < t → (g).jump i j ≠ 0 → j ∈ E)
    (hH : ∀ j ∈ E, ENNReal.ofReal (response g 1 j b') ≤ H)
    (hw : ∀ j ∈ E, ∀ w, Peak F j w → 1 ≤ W j w) :
    ENNReal.ofReal (Real.exp (-(6*β))) * (∑' w, B w) ≤
      H * ∑ j ∈ band F t U E, ∑' w, W j w * ordinary g 1 a' j w := by
  let hit := fun z => t ≤ F z
  have hsup (w) (h : B w ≠ 0) := ordinary_first (hit := hit) g 1
    (ne_of_gt ((pos_iff_ne_zero.mpr h).trans_le (hB w))) hb
  let Y := fun w => ∑ j ∈ band F t U E, W j w * ordinary g 1 a' j w
  have hid : (∑' w, Y w) = ∑ j ∈ band F t U E, ∑' w, W j w * ordinary g 1 a' j w :=
    Summable.tsum_finsetSum (f := fun j w => W j w * ordinary g 1 a' j w)
      fun _ _ => CompleteLattice.summable
  rw [← hid,Cut.supported B hsup,← ENNReal.tsum_mul_left]
  refine le_trans ?_ (mul_le_mul_right (tsum_comp_le_tsum_of_injective
    (Cut.prefix_injective (hit := hit) (good := fun _ => True)) Y) H)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun c => ?_
  rcases c with ⟨⟨p,j⟩,hj,hp,hg⟩
  change t ≤ F j at hj
  change ∀ x ∈ p, ¬t ≤ F x at hp
  change _ * (∑' v, B (p ++ j :: v)) ≤ H * Y (p ++ [j])
  by_cases he : ∀ v, B (p ++ j :: v) = 0
  · simp only [he,tsum_zero,mul_zero,zero_le]
  push Not at he
  obtain ⟨v,hv⟩ := he
  have hn : ordinary g 1 a' b' (p ++ j :: v) ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hv).trans_le (hB _))
  obtain ⟨i,hi,hij⟩ := ordinary_last_step (fun h : a' = j => ha.not_ge (h.symm ▸ hj)) hn
  have hl := (hstep i j hij).trans_lt (add_lt_add_left (lt_of_not_ge (hp i hi)) U)
  have hm := hwin _ hv j (by simp) hj i (lt_of_not_ge (hp i hi)) hij
  have ht : j ∈ band F t U E := Finset.mem_filter.mpr ⟨hm,hj,hl⟩
  have hh := hw j hm (p ++ [j]) (peak_of_first hj hp)
  refine le_trans (mul_le_mul_right (tsum_le_tsum fun v => hB (p ++ j :: v)) _)
    ((replace_suffix hβ Λ a' b' j p (fun hj' => hp j hj' hj)).trans ?_)
  refine (mul_le_mul_left (hH j hm) _).trans (mul_le_mul_right ?_ H)
  exact (one_mul (ordinary g 1 a' j (p ++ [j]))).ge.trans <| (mul_le_mul_left hh _).trans
    (Finset.single_le_sum (f := fun z => W z (p ++ [j]) * ordinary g 1 a' z (p ++ [j]))
      (fun _ _ => zero_le) ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing
end
