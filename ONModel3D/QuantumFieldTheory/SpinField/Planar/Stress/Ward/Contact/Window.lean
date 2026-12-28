module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Integral

/-! Resolution of a compact tensor window into scalar functions times
the six quarter-turn modes. Each mode has a finite total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {A : Point 2 → Tensor} {n : ℕ} {f : Fin n → SpinTest 2}
  {μ : FieldLaw 2} {K₀ : Kernel 2} {h : ℝ}

theorem component_smooth (hA : IsWindow A) (a : Mode) :
    ContDiff ℝ ∞ (fun x => component a (A x)) := by
  by_cases ha : a.2
  · simp only [component, ha, ite_true]
    exact hA.2.2 _ _
  simp only [component, ha]
  exact ((hA.2.2 _ _).sub (hA.2.2 _ _)).div_const _

theorem component_compact (hA : IsWindow A) (a : Mode) :
    HasCompactSupport (fun x => component a (A x)) :=
  hA.1.comp_left (g := component a) (by simp [component])

theorem component_integrable (hA : IsWindow A) (a : Mode) :
    Integrable fun x => component a (A x) :=
  (component_smooth hA a).continuous.integrable_of_hasCompactSupport (component_compact hA a)

theorem component_window (hA : IsWindow A) (a : Mode) :
    IsWindow (fun x => component a (A x) • mode a) :=
  ⟨(component_compact hA a).comp_left (g := fun t => t • mode a) (zero_smul _ _),
    fun _ => (mode_symm a).smul _, fun _ _ => (component_smooth hA a).mul contDiff_const⟩

theorem gate_continuous (j : ℕ) (i : Fin n) :
    Continuous fun p : Point 2 × Config 2 n => gate j p.1 i p.2 := by
  simp only [gate_eq]
  refine continuous_finsetProd _ fun b _ => ?_
  have he : Continuous fun p : Point 2 × Config 2 n => p.1 - p.2 b := by fun_prop
  have h₀ := (radialCut_smooth j).continuous.comp he
  have h₁ := (radialCut_smooth (j+1)).continuous.comp he
  unfold legCut
  by_cases h : b = i
  · subst b
    simp only [ite_true, shellCut, innerCut, Bool.false_eq_true, ite_false]
    exact h₁.sub h₀
  simp only [h, ite_false, stagedCut, innerCut, Bool.false_eq_true]
  by_cases hb : b.val < i.val
  · simpa only [hb, ite_true, Function.comp_def] using h₁
  simpa only [hb, ite_false, Function.comp_def] using h₀

def channel (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ) (j : ℕ)
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (i : Fin n) (l : Fin n → Fin 2)
    (a : Mode) (p : Point 2 × Config 2 n) : ℝ :=
  gate j p.1 i p.2 *
    (splitStress G Δ B h (component a (A p.1) • mode a) p.1 (.inl ∘ l) p.2 *
      ∏ b, f b (p.2 b) (l b))

theorem channel_integrable (hm : RepresentsCompactMoments μ K₀) (hk : Conformal K₀ Δ)
    (hG : ∀ m (a : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ a) x = K₀ m a x)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hh : 0 < h)
    (j : ℕ) (i : Fin n) (l : Fin n → Fin 2) (a : Mode) :
    Integrable (channel G Δ B h j f A i l a) := by
  unfold channel
  refine Integrable.bdd_mul ?_ (gate_continuous j i).aestronglyMeasurable (c := 1)
    (Eventually.of_forall fun _ => (Real.norm_of_nonneg (gate_mem _ _ _ _).1).trans_le
      (gate_mem _ _ _ _).2)
  simp only [splitStress, mul_assoc, Finset.sum_mul]
  apply Integrable.const_mul
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro s _
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ fun b _ => pair_integrable hm hk hG hf (component_window hA a)
    hh k s l b

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
