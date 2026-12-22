module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Stop

/-! Every consecutive pair of a word with nonzero mass is a genuine
step of the original graph. This also applies to a first step into a
set that has never been read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q : I → ℝ} {a b i j : I} {u v : List I}

theorem ordinary_step (h : ordinary g q a b (u ++ i :: j :: v) ≠ 0) : g.jump i j ≠ 0 := by
  intro he
  have hz (t : History I) : ordinary g (t 0) i b (i :: j :: v) = 0 := by
    rw [ordinary]
    split
    · rw [run_cons,he,ENNReal.ofReal_zero,zero_mul,ENNReal.zero_div]
    · rfl
  apply h
  rw [ordinary_split]
  simp only [arrival,hz,zero_mul,run_zero,ENNReal.zero_div,ite_self]

theorem ordinary_last_step (ha : a ≠ j)
    (h : ordinary g q a b (u ++ j :: v) ≠ 0) :
    ∃ i ∈ u, g.jump i j ≠ 0 := by
  rcases List.eq_nil_or_concat u with rfl|⟨w,i,rfl⟩
  · exact (ha (Option.some.inj (ordinary_ends g q h).1).symm).elim
  · rw [List.concat_eq_append,List.append_assoc,List.singleton_append] at h
    exact ⟨i,by simp,ordinary_step h⟩

theorem ordinary_unit_step {β : ℝ} {hβ : 0 ≤ β} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {a b i j : ↥Λ} {u v : List ↥Λ}
    (h : ordinary (freeGraph hβ Λ) q a b (u ++ i :: j :: v) ≠ 0) :
    ‖j.val-i.val‖ = 1 := by
  obtain ⟨k,hk|hk⟩ := freeGraph_jump hβ Λ (ordinary_step h)
  · rw [hk,add_sub_cancel_left,Pi.norm_single,norm_one]
  · rw [norm_sub_rev,hk,add_sub_cancel_left,Pi.norm_single,norm_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
