module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Growth

/-! Pay for a polynomially growing local multiplier in the first
moment by cutting it one power above its natural scale. Only the
remainder uses the second moment of its input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

def raise (u : regular hk) : ℕ → regular hk
  | 0 => u
  | p+1 => times (raise u p) u

theorem raise_ae (u : regular hk) (p : ℕ) :
    ⇑(raise u p).val =ᵐ[q.toMeasure] fun x => (u.val x)^(p+1) := by
  induction p with
  | zero => simp [raise]
  | succ p ih =>
    rw [raise]
    refine (LocalTest.times_ae ..).trans ?_
    filter_upwards [ih] with x hx
    rw [Pi.mul_apply,hx,pow_succ _ (p+1)]

theorem grow_raise {u : ℕ → regular hk} {d : ℕ}
    (h : ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ n, moment p (u n) ≤ C * stageWeight d n)
    (p r : ℕ) (hr : 2 ≤ r) :
    ∃ C ≥ (0:ℝ), ∀ n, moment r (raise (u n) p) ≤ C * stageWeight (d*(p+1)) n := by
  induction p generalizing r with
  | zero => simpa only [raise,zero_add,mul_one] using h r hr
  | succ p ih =>
    obtain ⟨C,hC,h₁⟩ := ih (2*r) (by omega)
    obtain ⟨D,hD,h₂⟩ := h (2*r) (by omega)
    refine ⟨C*D,mul_nonneg hC hD,fun n => ?_⟩
    rw [raise,Nat.mul_succ d (p+1),weight_mul,mul_mul_mul_comm C D]
    exact (moment_product r _ _).trans (mul_le_mul (h₁ n) (h₂ n) (moment_nonneg ..)
      (mul_nonneg hC (weight_nonneg ..)))

theorem one (u : regular hk) : moment 1 u = ∫ x, |u.val x| ∂q.toMeasure := by
  rw [moment,Nat.cast_one,lpNorm_one_eq_integral_norm (Lp.memLp _).aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

theorem integrable (u : regular hk) : Integrable (fun x => |u.val x|) q.toMeasure :=
  ((Lp.memLp u.val).integrable (by norm_num)).abs

theorem clip {B : ℝ} (hB : 0 ≤ B) (p : ℕ) (u x : regular hk) :
    B^p * moment 1 (times u x) ≤ B^p * (B * moment 1 x) +
      moment 2 (raise u p) * moment 2 x := by
  refine le_trans ?_ (add_le_add le_rfl (moment_product 1 (raise u p) x))
  rw [one,one,one,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((integrable x).const_mul _ |>.const_mul _) (integrable _)]
  refine integral_mono_ae ((integrable _).const_mul _)
    ((((integrable x).const_mul _).const_mul _).add (integrable _)) ?_
  filter_upwards [LocalTest.times_ae u x,LocalTest.times_ae (raise u p) x,
    raise_ae u p] with ω h₁ h₂ h₃
  rw [h₁,h₂,Pi.mul_apply,Pi.mul_apply,h₃,abs_mul,abs_mul,abs_pow]
  rcases le_total |u.val ω| B with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (abs_nonneg _)) (pow_nonneg hB _))
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _))
  rw [pow_succ,mul_assoc]
  exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg hB _) (mul_nonneg hB (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB h _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
