module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every admissible reverse source can be integrated in one pass.
The loss of moment and of polynomial degree occurs only once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Meet.Green NonGaussian Real

private theorem tick {γ : ℝ} (hγ : 0 ≤ γ) (d : ℝ) (j i o : ℕ) :
    discount γ (((j+i:ℕ):ℤ)-o)*exp (-(d*i)) ≤
      discount γ (j-o)*exp (-(d-γ))^i := by
  rw [discount,discount,← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add]
  have he : (((((j+i:ℕ):ℤ)-o).natAbs):ℝ) ≤ ((j:ℤ)-o).natAbs+(i:ℝ) := by
    exact_mod_cast (show (((j+i:ℕ):ℤ)-o).natAbs ≤ ((j:ℤ)-o).natAbs+i by omega)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he hγ])

theorem weighted {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∀ a : ℕ, ∀ γ ∈ Set.Ioo (0:ℝ) d,
    ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r s n o : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η →
      (∀ j < n, Temporal.Realized ν hc (q j) ε L₀ (n-j)) →
      (∀ j < n, K.push (q j) = q (j+1)) → n ≤ s → 4 ≤ s → exp n ≤ 1+(s:ℝ) →
      ∀ {B : ℝ} {G : ℕ → Row A s}, 0 ≤ B →
      (∀ j < n, Cost (q j) k a (B*discount γ (j-o)) (G j)) →
      ∀ j ≤ n, Cost (q j) (2*k) (a+1) (C*B*discount γ (j-o))
        (backward (predict hc hκ hq s) G n j) := by
  obtain ⟨η,hη,L₀,h⟩ := charge hν
  refine ⟨η,hη,L₀,fun k hk => ?_⟩
  obtain ⟨d,hd,h⟩ := h k hk
  refine ⟨d,hd,fun a γ hγ => ?_⟩
  obtain ⟨P,hP,h⟩ := h a
  have ht := sub_pos.mpr (Sensor.ratio hγ.2)
  refine ⟨P*(1-exp (-(d-γ)))⁻¹,by positivity,?_⟩
  intro A _ _ _ _ r s n o K q κ ε hc hκ hq ho hr hε hreal hstep hn hs he B G hB hG j hj
  refine ⟨?_,fun N hN f => ?_⟩
  · have h₁ (i : ℕ) : along (predict hc hκ hq s) j i 1 = 1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [along,LinearMap.comp_apply,ih,predict_one]
    rw [backward_apply]
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [h₁]
    exact (hG (j+i) (by omega)).zero
  rw [on_word,← Real.norm_eq_abs]
  let U := P*B*discount γ (j-o)*(1+N)^(a+1)*normAt (q j) (2*k) f
  have hu : 0 ≤ U := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP.le hB)
    (discount_pos _ _).le) (by positivity)) (normAt_nonneg _ _ _)
  refine (Sensor.partial_bound hu hγ.2 _ (fun i hi => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    have hex : exp i ≤ 1+(s:ℝ) := (Real.exp_le_exp.mpr (Nat.cast_le.mpr (by omega : i ≤ n))).trans he
    have ht₀ := h hc hκ (q := fun t => q (j+t)) (fun t => hq (j+t)) hN ho hr hε
      (hreal j (by omega)) (fun t ht => hstep (j+t) (by omega)) hi.le (by omega) hs hex
      (mul_nonneg hB (discount_pos _ _).le) (hG (j+i) (by omega)) f
    refine ht₀.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (tick hγ.1.le d j i o)
      (show 0 ≤ P*B*(1+N)^(a+1)*normAt (q j) (2*k) f from
        mul_nonneg (by positivity) (normAt_nonneg _ _ _))
    unfold U
    simpa only [Nat.add_zero,mul_assoc,mul_comm,mul_left_comm] using h₁
  · unfold U
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
