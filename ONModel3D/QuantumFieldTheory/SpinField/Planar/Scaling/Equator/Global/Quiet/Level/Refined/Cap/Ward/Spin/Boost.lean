module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Evolution
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The imaginary rotation solves the real two-component equation
within one Casimir eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open StressTensor.Unitarity
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {β t : ℝ} {x y : E}

variable [FiniteDimensional ℝ E] {m : ℕ} {v : E}

theorem boost (h : A.C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → E, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-A.X (G t)) t ∧ HasDerivAt G (A.X (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      A.C (F t) = ((m:ℝ)*(m+1)) • F t ∧ A.C (G t) = ((m:ℝ)*(m+1)) • G t := by
  let b := (m:ℝ)*(m+1)
  let V := sector A b
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let u : V := ⟨v,(mem_sector A).mpr h⟩
  let J : V →L[ℝ] V := LinearMap.toContinuousLinearMap (generator A b)
  have hb : ‖block J‖ ≤ (m:ℝ) :=
    block_norm J (Nat.cast_nonneg _) fun w => speed A (m := m) ((mem_sector A).mp w.property)
  let f := evolution (block J) (u,0)
  have h₀ : f 0 = (u,0) := evolution_zero _ _
  refine ⟨fun t => (f t).1.val,fun t => (f t).2.val,?_,?_,?_⟩
  · exact congrArg (fun w : V × V => w.1.val) h₀
  · exact congrArg (fun w : V × V => w.2.val) h₀
  intro t
  have hd : HasDerivAt f (block J (f t)) t := evolution_deriv _ _ _
  let L : V × V →L[ℝ] E := V.subtypeL.comp (ContinuousLinearMap.fst ℝ V V)
  let R : V × V →L[ℝ] E := V.subtypeL.comp (ContinuousLinearMap.snd ℝ V V)
  have hnorm : ‖f t‖ ≤ Real.exp (m*|t|) * ‖v‖ := by
    have he := evolution_norm _ hb (u,0) t
    rw [Prod.norm_mk u (0:V),norm_zero,max_eq_left (norm_nonneg _)] at he
    exact he
  exact ⟨L.hasFDerivAt.comp_hasDerivAt t hd,R.hasFDerivAt.comp_hasDerivAt t hd,
    (norm_fst_le _).trans hnorm,(norm_snd_le _).trans hnorm,
    (mem_sector A).mp (f t).1.property,(mem_sector A).mp (f t).2.property⟩

theorem boost_cycle (h : A.C v = ((m:ℝ)*(m+1)) • v) :
    ∃ F G : ℝ → E, F 0 = v ∧ G 0 = 0 ∧ ∀ t : ℝ,
      HasDerivAt F (-A.Y (G t)) t ∧ HasDerivAt G (A.Y (F t)) t ∧
      ‖F t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧ ‖G t‖ ≤ Real.exp (m*|t|) * ‖v‖ ∧
      A.C (F t) = ((m:ℝ)*(m+1)) • F t ∧ A.C (G t) = ((m:ℝ)*(m+1)) • G t := by
  obtain ⟨F,G,hF,hG,h'⟩ := boost (cycle A) (m := m) (v := v) (by rw [cycle_C,h])
  refine ⟨F,G,hF,hG,fun t => ?_⟩
  have ht := h' t
  rw [cycle_C,cycle_C] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
