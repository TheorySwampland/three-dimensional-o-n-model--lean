module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Letter

/-! Adjoin a missing origin and sum its label. The signed part
then vanishes because the direction has total mass zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open Finset

private def fill (S : Finset Site) (x : ↥S → A) (a : A) (i : ↥(insert 0 S)) : A :=
  if h : i.val ∈ S then x ⟨i.val,h⟩ else a

omit [Fintype A] in
private theorem fill_zero {S : Finset Site} (hz : 0 ∉ S) (x : ↥S → A) (a : A) :
    fill S x a ⟨0,mem_insert_self ..⟩ = a := dite_eq_right hz

private theorem rest {S : Finset Site} (hz : 0 ∉ S) (W : Reader A)
    (x : ↥S → A) (a : A) (ω : Field 2) :
    (∏ i ∈ univ.erase (⟨0,mem_insert_self ..⟩ : ↥(insert 0 S)),
      (W.sensor.read ω i.val).mass (fill S x a i)) = probability W S x ω := by
  symm
  let e : ↥S → ↥(insert 0 S) := fun i => ⟨i.val,mem_insert_of_mem i.property⟩
  refine prod_bij (fun i _ => e i) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_erase.mpr ⟨fun h => hz (by
      have he : i.val = 0 := congrArg (@Subtype.val Site (· ∈ insert 0 S)) h
      exact he ▸ i.property),
      mem_univ _⟩
  · exact fun i _ j _ h => Subtype.ext (congrArg (@Subtype.val Site (· ∈ insert 0 S)) h)
  · intro i hi
    have hn : i.val ≠ 0 := fun h => (mem_erase.mp hi).1 (Subtype.ext h)
    exact ⟨⟨i.val,(mem_insert.mp i.property).resolve_left hn⟩,mem_univ _,rfl⟩
  intro i _
  simp only [e,fill,dite_eq_left i.property]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {W : Reader A} {q : Letters A}
    {H : Field 2 → ℝ} {V : Field 2 → A → ℝ} {F : Hilbert q}

theorem unseen (h : Report μ W F H V) (hH : Measurable H)
    (hV : ∀ b, Measurable (fun ω => V ω b))
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B)
    (hs : ∀ ω, ∑ b, V ω b = 0) {S : Finset Site} (hz : 0 ∉ S) (x : ↥S → A) :
    ⟪(Hilbert.tests q).word S x,F⟫ =
      ∫ ω, score W H V S x 0 ω ∂μ.toMeasure := by
  let T := insert (0 : Site) S
  have hT : 0 ∈ T := mem_insert_self ..
  have hu : S ⊆ T := subset_insert ..
  have he : (Hilbert.tests q).word S x =
      ∑ a : A, (Hilbert.tests q).word T (fill S x a) := by
    rw [(Hilbert.tests q).split S T hu x]
    symm
    refine sum_bij (fun a _ => fill S x a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      funext i
      exact dite_eq_left i.property
    · intro a _ b _ he
      simpa only [fill_zero hz] using congrFun he (⟨0,hT⟩ : ↥T)
    intro y hy
    refine ⟨y ⟨0,hT⟩,mem_univ _,?_⟩
    funext i
    by_cases hi : i.val ∈ S
    · rw [fill,dite_eq_left hi]
      exact (congrFun (mem_filter.mp hy).2 ⟨i.val,hi⟩).symm
    rw [fill,dite_eq_right hi]
    exact congrArg y (Subtype.ext ((mem_insert.mp i.property).resolve_right hi).symm)
  have hh (a) : ⟪(Hilbert.tests q).word T (fill S x a),F⟫ =
      ∫ ω, score W H V T (fill S x a) 0 ω ∂μ.toMeasure := by
    simp_rw [score_origin W H V T hT]
    exact h _ _ _
  rw [he,sum_inner]
  simp_rw [hh]
  rw [← integral_finsetSum _ fun a _ => score_integrable μ W hH hV hb T (fill S x a)]
  apply integral_congr_ae
  filter_upwards with ω
  have hp (a : A) :
      score W H V T (fill S x a) 0 ω =
        (H ω * (W.law ω).mass a + V ω a) * probability W S x ω := by
    rw [score_origin W H V T hT,inserted,probability,← mul_prod_erase _ _
      (mem_univ (⟨0,hT⟩ : ↥T)),fill_zero hz,origin,rest hz,add_mul,mul_assoc]
  simp_rw [hp]
  rw [← sum_mul,sum_add_distrib,← mul_sum,hs,(W.law ω).total]
  simp [score,hz]

theorem any_word (h : Report μ W F H V) (hH : Measurable H)
    (hV : ∀ b, Measurable (fun ω => V ω b))
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B)
    (hs : ∀ ω, ∑ b, V ω b = 0) (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests q).word S x,F⟫ =
      ∫ ω, score W H V S x 0 ω ∂μ.toMeasure := by
  by_cases hz : 0 ∈ S
  · simp_rw [score_origin W H V S hz]
    exact h _ _ _
  exact unseen h hH hV hb hs hz x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
