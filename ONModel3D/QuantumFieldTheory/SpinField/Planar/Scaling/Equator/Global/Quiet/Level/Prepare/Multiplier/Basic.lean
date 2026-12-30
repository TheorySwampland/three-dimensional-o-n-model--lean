module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
import Mathlib.Tactic.Positivity

/-! A bounded real random variable acts by multiplication before the
projection to the plane, through a self-adjoint operator of the physical
algebra after embedding. Such actions are closed under finite sums. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical MeasureTheory
open Recovery.Plane (project space)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2}

/-- An operator in M acting by multiplication by X on projected readings. -/
def Multiplier (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H) (c : ℝ) (X : Field 2 → ℝ) : Prop :=
  ∃ B ∈ M, IsSelfAdjoint B ∧ ‖B‖ ≤ c ∧ ∀ Y : Lp ℂ 2 Q.toMeasure,
    ∃ Z : Lp ℂ 2 Q.toMeasure, ⇑Z =ᵐ[Q.toMeasure] (fun ω => (X ω : ℂ) * Y ω) ∧
      B (j (project Q Y)) = j (project Q Z)

namespace Multiplier

variable {j : space Q →ₗᵢ[ℂ] H} {M N : VonNeumannAlgebra H} {c d : ℝ} {X X' : Field 2 → ℝ}

theorem operator (h : Multiplier M j c X) :
    ∃ B ∈ M, IsSelfAdjoint B ∧ ‖B‖ ≤ c ∧ ∀ Y Z : Lp ℂ 2 Q.toMeasure,
      ⇑Z =ᵐ[Q.toMeasure] (fun ω => (X ω : ℂ) * Y ω) → B (j (project Q Y)) = j (project Q Z) := by
  obtain ⟨B,hm,hs,hb,he⟩ := h
  refine ⟨B,hm,hs,hb,fun Y Z hz => ?_⟩
  obtain ⟨V,hv,hV⟩ := he Y
  rwa [show Z = V from Lp.ext (hz.trans hv.symm)]

theorem mono (h : Multiplier M j c X) (hm : M ≤ N) (hc : c ≤ d) : Multiplier N j d X := by
  obtain ⟨B,hB,hs,hb,he⟩ := h
  exact ⟨B,hm hB,hs,hb.trans hc,he⟩

theorem congr (h : Multiplier M j c X) (he : X =ᵐ[Q.toMeasure] X') : Multiplier M j c X' := by
  obtain ⟨B,hB,hs,hb,ha⟩ := h
  refine ⟨B,hB,hs,hb,fun Y => ?_⟩
  obtain ⟨Z,hz,hZ⟩ := ha Y
  exact ⟨Z,hz.trans (he.mono fun ω hω => by dsimp only; rw [hω]),hZ⟩

theorem zero (M : VonNeumannAlgebra H) (j : space Q →ₗᵢ[ℂ] H) :
    Multiplier M j 0 (fun _ => 0) := by
  refine ⟨0,zero_mem M,IsSelfAdjoint.zero _,(norm_zero).le,fun Y => ⟨0,?_,by simp⟩⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 Q.toMeasure] with ω hω
  simp only [hω,Pi.zero_apply,Complex.ofReal_zero,zero_mul]

theorem add (h : Multiplier M j c X) (h' : Multiplier M j d X') :
    Multiplier M j (c+d) (fun ω => X ω + X' ω) := by
  obtain ⟨B,hB,hs,hb,ha⟩ := h
  obtain ⟨C,hC,ht,hc,hf⟩ := h'
  refine ⟨B+C,add_mem hB hC,hs.add ht,(norm_add_le _ _).trans (add_le_add hb hc),fun Y => ?_⟩
  obtain ⟨Z,hz,hZ⟩ := ha Y
  obtain ⟨W,hw,hW⟩ := hf Y
  refine ⟨Z+W,?_,by rw [add_apply,hZ,hW,map_add,map_add]⟩
  filter_upwards [Lp.coeFn_add Z W,hz,hw] with ω h₁ h₂ h₃
  rw [h₁,Pi.add_apply,h₂,h₃,Complex.ofReal_add,add_mul]

theorem smul (a : ℝ) (h : Multiplier M j c X) :
    Multiplier M j (|a| * c) (fun ω => a * X ω) := by
  obtain ⟨B,hB,hs,hb,ha⟩ := h
  refine ⟨(a:ℂ) • B,M.toStarSubalgebra.smul_mem hB _,?_,?_,fun Y => ?_⟩
  · rw [IsSelfAdjoint,star_smul,hs.star_eq]
    simp
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · obtain ⟨Z,hz,hZ⟩ := ha Y
    refine ⟨(a:ℂ) • Z,?_,by rw [smul_apply,hZ,map_smul,map_smul]⟩
    filter_upwards [Lp.coeFn_smul (a:ℂ) Z,hz] with ω h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,smul_eq_mul,Complex.ofReal_mul,mul_assoc]

theorem sum {ι : Type*} (s : Finset ι) {V : ι → Field 2 → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Multiplier M j (b i) (V i)) :
    Multiplier M j (∑ i ∈ s, b i) (fun ω => ∑ i ∈ s, V i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero M j
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Multiplier
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
