module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! On the near side, averaging a two-point difference with its reflection
gives two sine insertions in the difference angles. The same change of
variables works for every entry of the matrix tested by the linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type} (F : Position.Fold I)

def angles : Sample I →* (I → Circle) where
  toFun := turn F
  map_one' := by
    funext i
    simp [turn]
  map_mul' := by
    intro z w
    funext i
    simp only [turn, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    split
    · rfl
    split
    · ac_rfl
    · rw [mul_div_mul_comm]

theorem angles_surjective : Function.Surjective (angles F) := by
  intro z
  obtain ⟨⟨a,b⟩,h⟩ := doubleAngles_surjective I (z ∘ F.mirror,z)
  have hs (i : I) : a i / b i = z (F.mirror i) := congrFun (congrArg Prod.fst h) i
  have ht (i : I) : a i * b i = z i := congrFun (congrArg Prod.snd h) i
  let A (i : I) := if F.level i = 0 then z i else a i
  refine ⟨(A,b),?_⟩
  funext i
  change turn F (A,b) i = z i
  rcases lt_trichotomy (F.level i) 0 with hi | hi | hi
  · rw [turn_near F _ hi]
    simpa only [A, ite_eq_right hi.ne] using ht i
  · rw [turn_fixed F _ hi]
    exact ite_eq_left hi
  · have hn : near F (F.mirror i) := by rw [near, F.flip]; omega
    have he := turn_mirror F (A,b) hn
    rw [F.involutive i] at he
    rw [he]
    simp only [A, F.flip, neg_eq_zero, ite_eq_right hi.ne', hs, F.involutive i]

private theorem signal_sum (z : Sample I) {i j : I} (hi : near F i) (hj : near F j) :
    re (turn F z i / turn F z j) - re (turn F z i / turn F z (F.mirror j)) +
      (re (turn F z (F.mirror i) / turn F z (F.mirror j)) -
        re (turn F z (F.mirror i) / turn F z j)) =
    2 * signal z.1 (second 1 z) i j := by
  rw [turn_near F z hi, turn_near F z hj, turn_mirror F z hi, turn_mirror F z hj]
  simp only [signal, second, Pi.one_apply, one_mul, re, im, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

variable [Fintype I] [Fintype E]

theorem integral_turn {f : (I → Circle) → ℝ} (hf : Continuous f) :
    (∫ z, f (turn F z) ∂law I) = ∫ z, f z ∂product I := by
  have hp : MeasurePreserving (angles F) ((product I).prod (product I)) (product I) :=
    MonoidHom.measurePreserving (continuous_turn F) (angles_surjective F) (by simp)
  exact (integral_map hp.aemeasurable hf.aestronglyMeasurable).symm.trans (by rw [hp.map_eq])

variable (g : Graph I E) (hs : Symmetric F g)

omit [Fintype I] in
include hs in
private theorem weight_reflect (z : I → Circle) :
    angleWeight g.charge g.coupling 1 (z ∘ F.mirror) = angleWeight g.charge g.coupling 1 z := by
  rw [Position.Fold.angleWeight_eq, Position.Fold.angleWeight_eq]
  congr 1
  exact hs.reflect (fun i j => re (z i / z j)) (fun i j => by rw [← inv_div, Position.Fold.re_inv])

include hs in
private theorem integral_signal {i j : I} (hi : near F i) (hj : near F j) :
    (∫ z : Sample I, angleWeight g.charge g.coupling 1 (turn F z) *
      signal z.1 (second 1 z) i j ∂law I) =
      partition g.charge g.coupling 1 * difference F g i j := by
  let W := angleWeight g.charge g.coupling 1
  let A (z : I → Circle) := (re (z i / z j) - re (z i / z (F.mirror j))) * W z
  have hW : Continuous W := continuous_angleWeight _ _ _
  have hc (k : I) : Continuous fun z : I → Circle => re (z i / z k) :=
    continuous_re.comp ((continuous_apply i).div' (continuous_apply k))
  have hA : Continuous A := ((hc _).sub (hc _)).mul hW
  have hB : Continuous fun z => A (z ∘ F.mirror) :=
    hA.comp (continuous_pi fun k => continuous_apply (F.mirror k))
  have hr : (∫ z, A z ∂product I) + (∫ z, A z ∂product I) =
      2 * ∫ z : Sample I, W (turn F z) * signal z.1 (second 1 z) i j ∂law I := by
    nth_rw 2 [← F.integral_flip hA]
    rw [← integral_add (hA.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hB.integrable_of_hasCompactSupport (.of_compactSpace _)),
      ← integral_turn F (f := fun z => A z + A (z ∘ F.mirror)) (hA.add hB), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [A, W, Function.comp_apply]
    rw [F.involutive j, weight_reflect F g hs, ← add_mul, signal_sum F z hi hj]
    ring
  rw [← two_mul] at hr
  refine (mul_left_cancel₀ two_ne_zero hr.symm).trans ?_
  have hi' (k : I) : Integrable (fun z : I → Circle => re (z i / z k) * W z) (product I) :=
    ((hc k).mul hW).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [A, sub_mul]
  rw [integral_sub (hi' _) (hi' _), difference, response_one, response_one,
    fourier, fourier, ← sub_div, mul_div_cancel₀ _ (partition_pos _ _ _).ne']
  rfl

/-- It suffices to test the cost with the sine insertions in the two-angle
integral. Only the entries on the chosen side enter the payoff. -/
theorem comparison_of_integral {I E : Type} [Fintype I] [Fintype E] (F : Position.Fold I)
    (g : Graph I E) (hs : Symmetric F g) (h : ∀ c P, Supported F P → Admissible P →
      Lower (interior F g) c P → 0 ≤ ∫ z : Sample I, (c + P (signal z.1 (second 1 z))) *
        angleWeight g.charge g.coupling 1 (turn F z) ∂law I) : Comparison F g := by
  intro c P hp ha hl
  let W := angleWeight g.charge g.coupling 1
  let Z := partition g.charge g.coupling 1
  let A (z : Sample I) := W (turn F z) • signal z.1 (second 1 z)
  have hW : Continuous W := continuous_angleWeight _ _ _
  have hT := hW.comp (continuous_turn F)
  have hA : Continuous A := hT.smul (continuous_signal 1)
  have hi : Integrable A (law I) := hA.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hP : P (∫ z, A z ∂law I) = P (Z • difference F g) := by
    refine hp _ _ fun i j hi' hj' => ?_
    rw [eval_integral (integrable_pi_iff.mp hi) i,
      eval_integral (integrable_pi_iff.mp (integrable_pi_iff.mp hi i)) j]
    exact integral_signal F g hs hi' hj'
  have he (z : Sample I) : (c + P (signal z.1 (second 1 z))) * W (turn F z) =
      c * W (turn F z) + P (A z) := by
    dsimp only [A]
    rw [map_smul, smul_eq_mul, add_mul, mul_comm (P _) (W _)]
  have h₀ := h c P hp ha hl
  change 0 ≤ ∫ z : Sample I, (c + P (signal z.1 (second 1 z))) * W (turn F z) ∂law I at h₀
  simp_rw [he] at h₀
  have h₁ : Integrable (fun z => c * W (turn F z)) (law I) :=
    (hT.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have h₂ : Integrable (fun z => P (A z)) (law I) :=
    (P.continuous.comp hA).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add h₁ h₂,
    integral_const_mul, integral_turn F hW, P.integral_comp_comm hi, hP, map_smul, smul_eq_mul] at h₀
  change 0 ≤ c * Z + Z * P (difference F g) at h₀
  rw [mul_comm c, ← mul_add] at h₀
  exact nonneg_of_mul_nonneg_right h₀ (partition_pos _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
