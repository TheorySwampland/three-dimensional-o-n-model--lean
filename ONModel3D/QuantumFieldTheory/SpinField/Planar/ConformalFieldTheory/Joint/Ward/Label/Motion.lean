module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-! # Moving all positions and polarizations together

The derivative of a word along a curve is the derivative in the positions
plus one term for the change of each label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

variable {G : Mixed} {n : ℕ} {l : Fin n → Label} {x : Config 2 n}

theorem IsPolarized.smoothAt (hG : IsPolarized G) (l : Fin n → Label)
    (hx : Function.Injective x) : ContDiffAt ℝ ∞ (G n l) x :=
  (hG.smooth n l).contDiffAt
    ((Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds hx)

theorem IsPolarized.differentiableAt (hG : IsPolarized G) (l : Fin n → Label)
    (hx : Function.Injective x) : DifferentiableAt ℝ (G n l) x :=
  (hG.smoothAt l hx).differentiableAt (by simp)

namespace Slot

/-- Expansion in the unit labels of any word with the same species. -/
theorem expand_same (hG : IsPolarized G) (hx : Function.Injective x) {m : Fin n → Label}
    (hm : ∀ i, assemble (m i) = assemble (l i)) :
    G n m x = ∑ κ : Fin n → Index, (∏ i, coordinate (m i) (κ i)) * G n (unit l κ) x := by
  rw [← expand hG l hx fun i => coordinate (m i)]
  refine congrArg (fun q => G n q x) (funext fun i => ?_)
  rw [← hm, assemble_coordinate]

theorem moving (hG : IsPolarized G) (hx : Function.Injective x)
    {p : ℝ → Config 2 n} {v : Config 2 n} (h₀ : p 0 = x) (hp : HasDerivAt p v 0)
    {q : ℝ → Fin n → Label} {r : Fin n → Label} (hq : q 0 = l)
    (hs : ∀ t i, assemble (q t i) = assemble (l i))
    (hr : ∀ i, assemble (r i) = assemble (l i))
    (hd : ∀ i k, HasDerivAt (fun t => coordinate (q t i) k) (coordinate (r i) k) 0) :
    HasDerivAt (fun t => G n (q t) (p t))
      (fderiv ℝ (G n l) x v + ∑ i, G n (Function.update l i (r i)) x) 0 := by
  have ho := Stress.Fixed.Construction.isOpen_injective_config n
  have he : ∀ᶠ t in 𝓝 (0:ℝ), G n (q t) (p t) =
      ∑ κ : Fin n → Index, (∏ i, coordinate (q t i) (κ i)) * G n (unit l κ) (p t) := by
    have hc := hp.continuousAt.tendsto
    rw [h₀] at hc
    exact (hc.eventually (ho.eventually_mem hx)).mono fun t ht => expand_same hG ht (hs t)
  have hw (κ : Fin n → Index) : HasDerivAt (fun t => ∏ i, coordinate (q t i) (κ i))
      (∑ i, ∏ j, coordinate (Function.update l i (r i) j) (κ j)) 0 := by
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
      fun i _ => hd i (κ i)).congr_deriv (Finset.sum_congr rfl fun i hi => ?_)
    rw [← Finset.prod_erase_mul _ _ hi, Function.update_self, hq, smul_eq_mul]
    refine congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hu (κ : Fin n → Index) : HasDerivAt (fun t => G n (unit l κ) (p t))
      (fderiv ℝ (G n (unit l κ)) x v) 0 := by
    have hf : HasFDerivAt (G n (unit l κ)) (fderiv ℝ (G n (unit l κ)) x) (p 0) := by
      rw [h₀]
      exact (hG.differentiableAt _ hx).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hp
  have ht := HasDerivAt.fun_sum (u := Finset.univ) fun κ _ => (hw κ).mul (hu κ)
  refine (ht.congr_of_eventuallyEq he).congr_deriv ?_
  have hf : fderiv ℝ (G n l) x v = ∑ κ : Fin n → Index,
      (∏ i, coordinate (l i) (κ i)) * fderiv ℝ (G n (unit l κ)) x v := by
    have ha : G n l =ᶠ[𝓝 x] fun y => ∑ κ : Fin n → Index,
        (∏ i, coordinate (l i) (κ i)) * G n (unit l κ) y :=
      (ho.eventually_mem hx).mono fun y hy => expand_same hG hy fun _ => rfl
    have hb := HasFDerivAt.fun_sum (u := Finset.univ) fun (κ : Fin n → Index) _ =>
      ((hG.differentiableAt (unit l κ) hx).hasFDerivAt.const_mul
        (∏ i, coordinate (l i) (κ i)))
    rw [ha.fderiv_eq, hb.fderiv, sum_apply]
    rfl
  have hv (i : Fin n) : G n (Function.update l i (r i)) x = ∑ κ : Fin n → Index,
      (∏ j, coordinate (Function.update l i (r i) j) (κ j)) * G n (unit l κ) x := by
    refine expand_same hG hx fun j => ?_
    by_cases h : j = i
    · subst j
      rw [Function.update_self, hr]
    · rw [Function.update_of_ne h]
  simp only [hf, hv, h₀, hq, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, add_comm]

/-- Differentiating the frame of one label at the identity. -/
theorem coordinate_deriv {Q : ℝ → Frame 2} {R : Frame 2} (h₀ : Q 0 = 1)
    (hd : ∀ a b, HasDerivAt (fun t => Q t a b) (R a b) 0) (m : Label) (k : Index) :
    HasDerivAt (fun t => coordinate (CurrentStressKernel.transform (Q t) m) k)
      (coordinate (CurrentStressKernel.rotate R m) k) 0 := by
  rcases m with (s | ⟨c, v⟩) | A
  · rcases k with a | a | a <;> exact hasDerivAt_const _ _
  · rcases k with a | a | a
    · exact hasDerivAt_const _ _
    · change HasDerivAt (fun t => ∑ b, Q t a b * v b) (∑ b, R a b * v b) 0
      exact HasDerivAt.fun_sum fun b _ => (hd a b).mul_const (v b)
    · exact hasDerivAt_const _ _
  · rcases k with a | a | ⟨a, b⟩
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · change HasDerivAt (fun t => (Q t * A * (Q t).transpose) a b)
        ((R * A + A * R.transpose) a b) 0
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun d _ =>
        (HasDerivAt.fun_sum (u := Finset.univ) fun c _ =>
          (hd a c).mul_const (A c d)).mul (hd b d)
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine h.congr_deriv ?_
      simp only [h₀, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Slot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
