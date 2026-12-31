module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Moment

/-! Pass simultaneously from ordinary compact polynomial insertions
to the actual initial probability law in any finite set of cells.
The input functional may contain further fixed exterior observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical Function
open Slot (Mass Local)
open Reference (Reader)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2} {n : ℕ}
    {Y : A → Mass F u} {T : Reader A} {v : Fin n → Field 2 → Field 2}
    {Z : Field 2 → ℝ} {f : (Fin n → Mass F u) → ℝ}

def Separate (f : (Fin n → Mass F u) → ℝ) : Prop :=
  ∀ (y : Fin n → Mass F u) (i : Fin n), Tested (fun M => f (Function.update y i M))

private theorem integral_at (i : Fin n) (x : Fin n → Field 2 → ℝ)
    (z : Field 2 → ℝ) (Z : Field 2 → ℝ) (μ : FieldLaw 2) :
    (∫ ω, (∏ j, Function.update x i z j ω) * Z ω ∂μ.toMeasure) =
      ∫ ω, z ω * ((∏ j ∈ univ.erase i, x j ω) * Z ω) ∂μ.toMeasure := by
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [← mul_prod_erase _ _ (mem_univ i),update_self,mul_assoc]
  exact congrArg (fun r => z ω * (r * Z ω))
    (prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])

theorem joint (hw : Admissible F η d)
    (hr : Represents g η d Y T) (hm : FirstZero.RegularLaw μ) (a : Fin n → A)
    (hv : ∀ i, MeasurePreserving (v i) μ.toMeasure μ.toMeasure)
    (hf : Separate f) (hZ : Moments μ Z)
    (hp : ∀ p : Fin n → Polynomial q, f (fun i => (p i).mass g hw) =
      ∫ ω, (∏ i, (p i).value (v i ω)) * Z ω ∂μ.toMeasure) :
    f (fun i => Y (a i)) =
      ∫ ω, (∏ i, (T.law (v i ω)).mass (a i)) * Z ω ∂μ.toMeasure := by
  have aux (s : Finset (Fin n)) (y : Fin n → Mass F u) (x : Fin n → Field 2 → ℝ)
      (h : ∀ i, if i ∈ s then y i = Y (a i) ∧ x i = (fun ω => (T.law (v i ω)).mass (a i))
        else ∃ p : Polynomial q, y i = p.mass g hw ∧ x i = (fun ω => p.value (v i ω))) :
      f y = ∫ ω, (∏ i, x i ω) * Z ω ∂μ.toMeasure := by
    induction s using Finset.induction_on generalizing y x with
    | empty =>
      simp only [notMem_empty,ite_false] at h
      choose p hy hx using h
      rw [funext hy,funext hx]
      exact hp p
    | @insert i s hi ih =>
      have hmom (j) : Moments μ (x j) := by
        specialize h j
        split_ifs at h
        · rw [h.2]
          exact (reader_moments μ T _).view (hv j)
        obtain ⟨p,_,he⟩ := h
        rw [he]
        exact (p.moments hm).view (hv j)
      have hz := ((Moments.prod (univ.erase i) hmom).mul hZ).square
      have he := h i
      rw [ite_eq_left (mem_insert_self ..)] at he
      have hh := coordinate_view hw hr hm (a i) (hv i) (hf y i) hz
      have hp' (p : Polynomial q) : f (Function.update y i (p.mass g hw)) =
          ∫ ω, p.value (v i ω) * ((∏ j ∈ univ.erase i, x j ω) * Z ω) ∂μ.toMeasure := by
        rw [← integral_at i x (fun ω => p.value (v i ω)) Z μ]
        refine ih _ _ (fun j => ?_)
        by_cases hj : j = i
        · subst j
          rw [ite_eq_right hi,update_self,update_self]
          exact ⟨p,rfl,rfl⟩
        rw [update_of_ne hj,update_of_ne hj]
        simpa only [mem_insert,hj,false_or] using h j
      have hl := hh hp'
      rw [← he.1,update_eq_self] at hl
      refine hl.trans ?_
      have ht := integral_at i x (x i) Z μ
      rw [update_eq_self,he.2] at ht
      exact ht.symm
  exact aux univ _ (fun i ω => (T.law (v i ω)).mass (a i))
    (fun i => by rw [ite_eq_left (mem_univ i)]; exact ⟨rfl,rfl⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
