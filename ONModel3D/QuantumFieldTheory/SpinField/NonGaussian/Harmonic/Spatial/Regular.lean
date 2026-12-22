module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial.Level

/-! On a configuration with distinct projections on all three axes, replace the representatives one site coordinate at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint translationSite norm_latticePoint_translationSite_sub_le)
open Long.Profile (Selected)
open scoped Topology
variable {α : Type*} {ι : Type} {f : Filter α}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : α → ℕ} {X Y : ι → Point 2}
    {x y z : α → ι → Site} {s t δ C η : ℝ} {i : ι} {j k : Fin 3}

variable [Fintype ι] [DecidableEq ι] {q : ι → Label}

def mix (T : Finset (ι × Fin 3)) (x y : α → ι → Site) :=
  fun a i j => if (i,j) ∈ T then y a i j else x a i j

omit [Fintype ι] in
theorem Lift.mix (hx : Lift f v x X) (hy : Lift f v y X) (T : Finset (ι × Fin 3)) :
    Lift f v (Spatial.mix T x y) X := by
  intro i
  refine tendsto_pi_nhds.mpr fun j => ?_
  by_cases he : (i,j) ∈ T
  · simpa only [point_apply,Spatial.mix,ite_eq_left he] using hy.coord i j
  simpa only [point_apply,Spatial.mix,ite_eq_right he] using hx.coord i j

omit [Fintype ι] in
theorem update (T : Finset (ι × Fin 3)) (i : ι) (j : Fin 3) (x y : α → ι → Site) :
    mix (insert (i,j) T) x y = isolated i (axis j)
      (fun a => y a i j - mix T x y a i j) (mix T x y) := by
  funext a b k
  by_cases he : b = i
  · subst b
    by_cases hj : k = j
    · subst k
      rw [isolated,ite_eq_left rfl,Pi.add_apply,Pi.smul_apply]
      simp [axis,mix]
    simp [isolated,axis,mix,hj,Pi.single_eq_of_ne]
  simp [isolated,mix,he]

def Regular (X : ι → Point 2) :=
  ∀ j : Fin 3, Function.Injective fun i => X i j

def Rigid (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) (q : ι → Label) (X : ι → Point 2) :=
  ∀ x y, Lift f v x X → Lift f v y X → Same ν f v q x y

omit [DecidableEq ι] in
theorem Sequence.regular_word (h : Sequence ν η f v) (q : ι → Label)
    (hi : Function.Injective X) (hp : Regular X) : Rigid ν f v q X := by
  classical
  intro x y hx hy
  have H (T : Finset (ι × Fin 3)) : Same ν f v q x (mix T x y) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [show mix ∅ x y = x by funext a i j; simp [mix]]
      exact Same.refl ν f v q x
    | @insert a T _ ih =>
      obtain ⟨i,j⟩ := a
      rw [update]
      have hj : Function.Injective ((axis j).height ∘ X) := by
        intro i k he
        exact hp j (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
          (show 2 * X i j = 2 * X k j from he))
      have ht := hx.mix hy T
      refine ih.trans (h.one q hi hj i ht ?_)
      simpa only [Int.cast_sub,sub_div,sub_self] using (hy.coord i j).sub (ht.coord i j)
  have he := H Finset.univ
  rwa [show mix Finset.univ x y = y by funext a i j; simp [mix]] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spatial
end
