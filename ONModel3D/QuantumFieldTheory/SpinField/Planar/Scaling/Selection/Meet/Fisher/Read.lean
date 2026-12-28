module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Strict

/-! Read the covariance of any square-integrable insertion on
a space of actual letter tests. The kernel consists exactly of the
constant insertions, independently of the chosen test norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Reading Reading.Orbit Reference
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Reading.Tests A E} {q : Letters A} {b : ℕ} {K : Channel b A}
    (Q : Sample B q) (hk : K.push q = q) {C : ℝ}

def read : Hilbert q →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (Hilbert q) ℝ).flip Q.embed).comp (response (source hk) hk)

theorem read_apply (f : Hilbert q) (g : E) :
    read Q hk f g = response (source hk) hk f (Q.embed g) := rfl

theorem read_one (f : Hilbert q) : read Q hk f B.one = 0 := by
  rw [read_apply,Q.one]
  exact response_one (source hk) hk f

theorem kernel (hm : Mixing.Bound q C) (f : Hilbert q) :
    read Q hk f = 0 ↔ f = (source hk).law f • (Hilbert.tests q).one := by
  constructor
  · intro he
    have hz : response (source hk) hk f = 0 := by
      apply total
      intro S x
      have h := DFunLike.congr_fun he (B.word S x)
      rw [read_apply,Q.word] at h
      exact h
    by_contra hf
    have hv := response_pos (source hk) hk hm (f := f) hf
    rw [hz,_root_.zero_apply] at hv
    exact (lt_irrefl _ hv)
  intro he
  ext g
  rw [read_apply,he,map_smul,_root_.smul_apply,response_symm,response_one,smul_zero]
  rfl

theorem injective (hm : Mixing.Bound q C) (L : V →L[ℝ] Hilbert q) (I : X →L[ℝ] V)
    (h : ∀ x (t : ℝ), L (I x) = t • (Hilbert.tests q).one → x = 0) :
    Function.Injective (((read Q hk).comp L).comp I) := by
  intro x y he
  apply sub_eq_zero.mp
  have hz : read Q hk (L (I (x-y))) = 0 := by
    rw [map_sub,map_sub,map_sub]
    exact sub_eq_zero.mpr he
  exact h _ _ ((kernel Q hk hm _).mp hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
