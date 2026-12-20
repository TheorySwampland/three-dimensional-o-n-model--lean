module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarComparison
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction
import Mathlib.Tactic.Ring

/-! Orthogonal pinning by positive polynomial peaks, ising-ii/annulus/twist.md,
lines 99–110. Expand each of the repeated factors into two constant terms
and a coordinate. The planar comparison allows repeated sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

variable {I E : Type} {n m : ℕ}

def quarter : Circle :=
  ⟨Complex.I, by
    change Complex.I ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_I]⟩

theorem coe_quarter : (quarter : ℂ) = Complex.I := rfl

theorem re_div_quarter (z : Circle) : XY.re (z / quarter) = XY.im z := by
  simp [XY.re, XY.im, div_eq_mul_inv, coe_quarter, Complex.mul_re]

def peak (S : Finset I) (a : Circle) (n : ℕ) (z : I → Circle) : ℝ :=
  ∏ i ∈ S, (2 + XY.re (z i / a)) ^ n

theorem peak_pos (S : Finset I) (a : Circle) (n : ℕ) (z : I → Circle) :
    0 < peak S a n z := by
  refine Finset.prod_pos fun i _ => pow_pos ?_ n
  have h : |XY.re (z i / a)| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  linarith only [(abs_le.mp h).1]

theorem continuous_peak (S : Finset I) (a : Circle) (n : ℕ) : Continuous (peak S a n) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_const.add (XY.continuous_re.comp
      ((continuous_apply i).div' continuous_const))).pow n

def word (a : Circle) (p : Fin n → I) (z : I → Circle) : ℝ :=
  ∏ i, XY.re (z (p i) / a)

theorem continuous_word (a : Circle) (p : Fin n → I) : Continuous (word a p) :=
  continuous_finsetProd _ fun i _ => XY.continuous_re.comp
    ((continuous_apply (p i)).div' continuous_const)

private theorem peak_induction (S : Finset I) (a : Circle) (n : ℕ)
    (P : ((I → Circle) → ℝ) → Prop)
    (ha : ∀ F G, P F → P G → P (fun z => F z + G z))
    (hw : ∀ m (p : Fin m → I), P (word a p)) : P (peak S a n) := by
  classical
  let f (q : ↥S × Fin n) (z : I → Circle) := 2 + XY.re (z q.1.val / a)
  have aux (A : Finset (↥S × Fin n)) :
      ∀ m (p : Fin m → I), P (fun z => (∏ q ∈ A, f q z) * word a p z) := by
    induction A using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, one_mul] using hw
    | @insert q A hq ih =>
      intro m p
      have h := ha _ _ (ha _ _ (ih m p) (ih m p)) (ih (m+1) (Fin.cons q.1.val p))
      refine Eq.mp (congrArg P ?_) h
      funext z
      rw [Finset.prod_insert hq]
      simp only [word, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, f]
      ring
  have h := aux Finset.univ 0 Fin.elim0
  refine Eq.mp (congrArg P ?_) h
  funext z
  simp only [Fintype.prod_prod_type, word, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    f, Finset.prod_const, Finset.card_univ, Fintype.card_fin, peak]
  exact Finset.prod_coe_sort S (fun i => (2 + XY.re (z i / a)) ^ n)

variable [Fintype E]

def graphWeight (x y : E → I) (J : E → ℝ) (z : I → Circle) : ℝ :=
  Real.exp (∑ e, J e * XY.re (z (x e) / z (y e)))

theorem continuous_graphWeight (x y : E → I) (J : E → ℝ) :
    Continuous (graphWeight x y J) :=
  (continuous_finsetSum _ fun e _ => continuous_const.mul
    (XY.continuous_re.comp ((continuous_apply (x e)).div' (continuous_apply (y e))))).rexp

variable [Fintype I] (x y : E → I) {J : E → ℝ}

theorem word_opposite (hJ : 0 ≤ J) (p : Fin n → I) (q : Fin m → I) :
    let W := graphWeight x y J
    (∫ z, W z ∂XY.product I) *
      (∫ z, word 1 p z * word quarter q z * W z ∂XY.product I) ≤
      (∫ z, word 1 p z * W z ∂XY.product I) *
        ∫ z, word quarter q z * W z ∂XY.product I := by
  intro W
  have hW (η : I → Spin 2) : W (XY.points I η) =
      Real.exp (∑ e, J e * ⟪(η (x e)).val, (η (y e)).val⟫_ℝ) := by
    simp only [XY.inner_eq]
    rfl
  have h₁ (η : I → Spin 2) (i : I) : XY.re (XY.points I η i) = (η i).val 0 :=
    congrFun (congrArg Prod.fst (Amplitude.coords_points η)) i
  have h₂ (η : I → Spin 2) (i : I) : XY.im (XY.points I η i) = (η i).val 1 :=
    congrFun (congrArg Prod.snd (Amplitude.coords_points η)) i
  have h (F : (I → Circle) → ℝ) :=
    (XY.points_preserving I).integral_comp (XY.points I).measurableEmbedding F
  rw [← h W, ← h (fun z => word 1 p z * word quarter q z * W z),
    ← h (fun z => word 1 p z * W z), ← h (fun z => word quarter q z * W z)]
  simp only [word, div_one, re_div_quarter, h₁, h₂]
  exact AxialComparison.planar_integral_comparison x y hJ (fun η => W (XY.points I η)) hW p q

private def Opposed (W F G : (I → Circle) → ℝ) : Prop :=
  Continuous F ∧ Continuous G ∧
    (∫ z, W z ∂XY.product I) * (∫ z, F z * G z * W z ∂XY.product I) ≤
      (∫ z, F z * W z ∂XY.product I) * ∫ z, G z * W z ∂XY.product I

private theorem Opposed.swap {W F G : (I → Circle) → ℝ} (h : Opposed W F G) :
    Opposed W G F := by
  refine ⟨h.2.1, h.1, ?_⟩
  simp only [mul_comm (G _) (F _)]
  exact h.2.2.trans_eq (mul_comm _ _)

private theorem Opposed.add {W F G H : (I → Circle) → ℝ} (hW : Continuous W)
    (hf : Opposed W F H) (hg : Opposed W G H) :
    Opposed W (fun z => F z + G z) H := by
  have hi {U : (I → Circle) → ℝ} (hu : Continuous U) :
      Integrable (fun z => U z * W z) (XY.product I) :=
    (hu.fun_mul hW).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hf.1.add hg.1, hf.2.1, ?_⟩
  simp only [add_mul]
  rw [integral_add (hi (hf.1.fun_mul hf.2.1)) (hi (hg.1.fun_mul hg.2.1)),
    integral_add (hi hf.1) (hi hg.1), mul_add, add_mul]
  exact add_le_add hf.2.2 hg.2.2

theorem peak_opposite (hJ : 0 ≤ J) (S T : Finset I) (n : ℕ) :
    let W := graphWeight x y J
    (∫ z, W z ∂XY.product I) *
      (∫ z, peak S 1 n z * peak T quarter n z * W z ∂XY.product I) ≤
      (∫ z, peak S 1 n z * W z ∂XY.product I) *
        ∫ z, peak T quarter n z * W z ∂XY.product I := by
  let W := graphWeight x y J
  have hc : Continuous W := continuous_graphWeight x y J
  suffices h : Opposed W (peak S 1 n) (peak T quarter n) from h.2.2
  refine peak_induction S 1 n (fun F => Opposed W F (peak T quarter n))
    (fun _ _ => Opposed.add hc) ?_
  intro k p
  apply Opposed.swap
  refine peak_induction T quarter n (fun G => Opposed W G (word 1 p))
    (fun _ _ => Opposed.add hc) ?_
  intro l q
  exact Opposed.swap ⟨continuous_word _ _, continuous_word _ _, word_opposite x y hJ p q⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
end
