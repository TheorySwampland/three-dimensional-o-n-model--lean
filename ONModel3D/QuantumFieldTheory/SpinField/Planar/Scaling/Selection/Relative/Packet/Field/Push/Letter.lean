module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report

/-! Each cylinder weight is a product of private probabilities.
The marked mass is bounded directly before dividing by its private law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open UniqueCFT.Report

theorem measurable_probability (W : Reader A) (S : Finset Site) (x : ↥S → A) :
    Measurable (probability W S x) :=
  Finset.measurable_prod _ fun i _ => W.sensor.measurable i.val (x i)

theorem probability_abs (W : Reader A) (S : Finset Site) (x : ↥S → A) (ω : Field 2) :
    |probability W S x ω| ≤ 1 := by
  let p := Law.array (fun i : ↥S => W.sensor.read ω i.val)
  change |p.mass x| ≤ 1
  rw [abs_of_pos (p.positive x)]
  exact p.le_one x

theorem measurable_inserted (W : Reader A) (V : Field 2 → A → ℝ)
    (hV : ∀ b, Measurable (fun ω => V ω b))
    (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A) :
    Measurable (inserted W V S hs x) :=
  (hV _).mul (Finset.measurable_prod _ fun i _ => W.sensor.measurable i.val (x i))

theorem inserted_abs (W : Reader A) (V : Field 2 → A → ℝ)
    (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A) (ω : Field 2) :
    |inserted W V S hs x ω| ≤ Variation V ω := by
  rw [inserted,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans
    (Finset.single_le_sum (f := fun a => |V ω a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => (Law.positive ..).le)]
  exact Finset.prod_le_one₀ (fun _ _ => (Law.positive ..).le) (fun _ _ => Law.le_one ..)

def score (W : Reader A) (H : Field 2 → ℝ) (V : Field 2 → A → ℝ) (S : Finset Site)
    (x : ↥S → A) (u : Site) (ω : Field 2) :=
  (H ω + if h : u ∈ S then V ω (x ⟨u,h⟩) / (W.law ω).mass (x ⟨u,h⟩) else 0) *
    probability W S x ω

theorem score_origin (W : Reader A) (H : Field 2 → ℝ) (V : Field 2 → A → ℝ)
    (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A) (ω : Field 2) :
    score W H V S x 0 ω = H ω * probability W S x ω + inserted W V S hs x ω := by
  rw [score,dite_eq_left hs,add_mul,inserted_eq]

theorem score_integrable (μ : FieldLaw 2) (W : Reader A)
    {H : Field 2 → ℝ} {V : Field 2 → A → ℝ}
    (hH : Measurable H) (hV : ∀ b, Measurable (fun ω => V ω b))
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B)
    (S : Finset Site) (x : ↥S → A) :
    Integrable (score W H V S x 0) μ.toMeasure := by
  obtain ⟨B,hB⟩ := hb
  have hi : Integrable (fun ω => H ω * probability W S x ω) μ.toMeasure :=
    Integrable.of_bound (hH.mul (measurable_probability W S x)).aestronglyMeasurable B
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (probability_abs ..)).trans (hB ω).1)
  by_cases hs : 0 ∈ S
  · rw [show score W H V S x 0 = _ from funext (score_origin W H V S hs x)]
    exact hi.add (Integrable.of_bound (measurable_inserted W V hV S hs x).aestronglyMeasurable B
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (inserted_abs ..).trans (hB ω).2))
  exact hi.congr (.of_forall fun ω => by rw [score,dite_eq_right hs,add_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
