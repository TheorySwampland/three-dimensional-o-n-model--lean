module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Support

/-! Separate the first exits of a labelled pair without discarding either continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {F : Reading I}

open Amplitude (traced before rest)

variable {D : I → Prop} {a b : I × I}

/-- Reindex both first exits before either of the two continuations. -/
theorem split_words (hb : Out D b) (H : Cost I) :
    (∑' u, ∑' v, H u v * (bare g a.1 b.1 u * bare g a.2 b.2 v)) =
      ∑' e : Flight I, ∑' d : Flight I, ∑' u, ∑' v,
        H (e.1++u) (d.1++v) * (Cut.prefix g D a.1 e.2 e.1 * Cut.prefix g D a.2 d.2 d.1 *
          (bare g e.2 b.1 u * bare g d.2 b.2 v)) := by
  let P (u : List I) := ∑' v, H u v * bare g a.2 b.2 v
  have hu := decompose g D a.1 b.1 hb.1 P
  refine Eq.trans ?_ (hu.trans ?_)
  · refine tsum_congr fun u => ?_
    unfold P
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun v => by ac_rfl
  refine tsum_congr fun e => ?_
  rw [tsum_comm (f := fun d : Flight I => fun u : List I => ∑' v,
    H (e.1++u) (d.1++v) * (Cut.prefix g D a.1 e.2 e.1 * Cut.prefix g D a.2 d.2 d.1 *
      (bare g e.2 b.1 u * bare g d.2 b.2 v)))]
  refine tsum_congr fun u => ?_
  unfold P
  rw [decompose g D a.2 b.2 hb.2,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  refine tsum_congr fun d => ?_
  rw [← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  exact tsum_congr fun v => by ac_rfl

theorem move_exchange (l u d v : List I) (hF : Measurable F) (p : I → ℝ) :
    move g ((l++u)++(d++v)) F p = move g ((l++d)++(u++v)) F p := by
  simp only [move,Signed.integrate_append]
  rw [integrate_comm u d (measurable_integrate v ((measurable_Z g).mul hF))]

/-- Preserve the inspected two prefixes and both complete suffixes.
Only the unread arms still carry a pending terminal stay. -/
theorem peel (a : I × I) (hb : Out D b) (p : I → ℝ) (K : List I → Cost I) :
    table g a b p (fun u v => K (before D u ++ before D v) (rest D u) (rest D v)) =
      traced g D a p (fun z l _ r => table g z b r (K l)) := by
  let P : Cost I := fun u v => K (before D u ++ before D v) (rest D u) (rest D v) *
    move g (u++v) 1 p
  have hs := split_words g (a := a) hb P
  refine Eq.trans ?_ (hs.trans ?_)
  · exact tsum_congr fun u => tsum_congr fun v => by simp only [P]; ac_rfl
  rw [traced_series g D a p (fun z l r => table g z b r (K l))
    (fun z l => measurable_table g z b (K l))]
  refine tsum_congr fun e => tsum_congr fun d => ?_
  rw [move_table,← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  by_cases he : Cut.prefix g D a.1 e.2 e.1 = 0
  · simp [he]
  by_cases hd : Cut.prefix g D a.2 d.2 d.1 = 0
  · simp [hd]
  by_cases hu : bare g e.2 b.1 u = 0
  · simp [hu]
  by_cases hv : bare g d.2 b.2 v = 0
  · simp [hv]
  obtain ⟨h₁,h₂⟩ := parts_of_nonzero g he hu
  obtain ⟨h₃,h₄⟩ := parts_of_nonzero g hd hv
  unfold P before rest
  rw [h₁,h₂,h₃,h₄,move_exchange g _ _ _ _ (F := 1) measurable_const]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
