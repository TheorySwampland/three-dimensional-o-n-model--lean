module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Blend

/-! Reindex a nested product of jets by the individual leaves. The two scalar tests need agree only on ordinary inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]


variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k t : ℕ} {m : Fin k → ℕ}

def scalar (T : Values n (X →L[ℝ] ℝ)) (x : X) := ∑ i, T i x • basis n i

theorem multiply_one (v : Values n X) :
    Local.multiply n (fun x : Fin 1 → X => x 0) (fun _ => v) = v := by
  conv_rhs => rw [← blend_basis v]
  funext l
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Index n)) _ _ fun σ => ?_
  simp only [Local.factor,Fin.prod_univ_one]
  rfl

def unfoldLeaves (e : (Σ i, Fin (m i)) ≃ Fin t) (I : Type) :
    (Fin t → I) ≃ (∀ i, Fin (m i) → I) where
  toFun σ i j := σ (e ⟨i,j⟩)
  invFun τ l := τ (e.symm l).1 (e.symm l).2
  left_inv σ := funext fun l => congrArg σ (e.apply_symm_apply l)
  right_inv τ := by
    funext i j
    exact congrArg (fun l : Σ i, Fin (m i) => τ l.1 l.2) (e.symm_apply_apply ⟨i,j⟩)

theorem leaf_product (e : (Σ i, Fin (m i)) ≃ Fin t) (σ : Fin t → Index n) :
    Local.factor σ = ∏ i, Local.factor (unfoldLeaves e (Index n) σ i) := by
  simp only [Local.factor,unfoldLeaves,Equiv.coe_fn_mk]
  rw [← Fintype.prod_sigma (f := fun l : Σ i, Fin (m i) => basis n (σ (e l)))]
  exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem nested (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => Y) Z)
    (g : ∀ i, (Fin (m i) → X) → Y) (U : ∀ i, Fin (m i) → Values n X) :
    Local.multiply n f (fun i => Local.multiply n (g i) (U i)) =
      blend (fun σ : ∀ i, Fin (m i) → Index n => ∏ i, Local.factor (σ i))
        (fun σ => f (fun i => g i (fun j => U i j (σ i j)))) :=
  multiply_blend (ι := fun i => Fin (m i) → Index n) f
    (fun _ => Local.factor) (fun i σ => g i (fun j => U i j (σ j)))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem fusion (e : (Σ i, Fin (m i)) ≃ Fin t)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin k => Y) Z)
    (g : ∀ i, (Fin (m i) → X) → Y) (r : (Fin t → X) → Z)
    (T W : Values n (Z →L[ℝ] ℝ)) (U : Fin t → Values n X)
    (h : ∀ x : Fin t → X, scalar T (f (fun i => g i (fun j => x (e ⟨i,j⟩)))) =
      scalar W (r x)) :
    pair T (Local.multiply n f (fun i => Local.multiply n (g i) (fun j => U (e ⟨i,j⟩)))) =
      pair W (Local.multiply n r U) := by
  have hr : Local.multiply n r U =
      blend Local.factor (fun σ : Fin t → Index n => r (fun i => U i (σ i))) := rfl
  rw [nested f g,hr,blend_pair,blend_pair]
  symm
  refine Fintype.sum_equiv (unfoldLeaves e (Index n)) _ _ fun σ => ?_
  rw [leaf_product e]
  exact congrArg (_ * ·) (h (fun i => U i (σ i))).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
