module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local representatives on every part of a window. Discounted bounds of
the removed coefficients and of the remaining inputs give one common
size, which grows only with the distance to the center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple

open Finset MeasureTheory NonGaussian Reference
open Carrier.Feedback (summed Represented)
open Meet.Reading (Hilbert)
open Real (exp)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

private theorem convolve {c γ A : ℝ} (hγ : 0 ≤ γ) (hc : γ < c) (hA : 0 ≤ A) (o : ℤ) {a : ℕ → ℝ}
    (j : ℕ) (ha : ∀ i < j, a i ≤ A*exp (γ*((i:ℤ)-o).natAbs)) :
    ∑ i ∈ range j, exp (-(c*((j:ℝ)-i)))*a i ≤
      (1-exp (-(c-γ)))⁻¹*A*exp (γ*((j:ℤ)-o).natAbs) := by
  have hr : exp (-(c-γ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have hterm (i : ℕ) (hi : i ∈ range j) : exp (-(c*((j:ℝ)-i)))*a i ≤
      A*exp (γ*((j:ℤ)-o).natAbs)*exp (-(c-γ))^(j-1-i) := by
    have hi' := mem_range.mp hi
    have h₁ : (((i:ℤ)-o).natAbs:ℝ) ≤ ((j:ℤ)-o).natAbs+(j-i:ℕ) := by
      exact_mod_cast (show ((i:ℤ)-o).natAbs ≤ ((j:ℤ)-o).natAbs+(j-i) by omega)
    rw [Nat.cast_sub hi'.le] at h₁
    have h₂ : ((j-1-i:ℕ):ℝ) ≤ j-i := by
      rw [← Nat.cast_sub hi'.le]
      exact_mod_cast (show j-1-i ≤ j-i by omega)
    refine (mul_le_mul_of_nonneg_left (ha i hi') (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,mul_assoc,← Real.exp_add,← Real.exp_natCast_mul,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    linarith only [mul_le_mul_of_nonneg_left h₁ hγ,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hc.le)]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum,sum_range_reflect (fun i => exp (-(c-γ))^i) j]
  refine (mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one (Real.exp_pos _).le
    hr).sum_le_tsum (range j) fun _ _ => by positivity) (by positivity)).trans_eq ?_
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  ring

variable {I : Type} [Fintype I]

/-- The common size of all representatives is linear in the discounted
bounds of the coefficients and of the inputs. -/
theorem represented {c γ C₁ d d' : ℝ} (hγ : 0 ≤ γ) (hc : γ < c) (hC₁ : 0 ≤ C₁) (hd' : 0 < d')
    (hd : d' ≤ d) : ∃ C > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] {q : ℕ → Letters A} (hh : ∀ i, Homogeneous (q i))
      {k n : ℕ} {D S T : ℝ} {o : ℕ} {M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ}
      {L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j)} {b : ℕ → ℕ → I → ℝ}
      {W : ∀ _ j : ℕ, Hilbert (q j)} {v : ℕ → ∀ l, Word A l → ℝ}
      {g : ℕ → ℕ → I → ∀ l, Word A l → ℝ} {w : ℕ → ℕ → ∀ l, Word A l → ℝ} {τ : ℕ → ℕ → ℝ},
      1 ≤ k → 0 ≤ S → 0 ≤ T →
      (∀ j ≤ n, Decays (q j) (2*k) d' D (v j)) →
      (∀ j ≤ n, ∀ i < j, ∀ x, Decays (q j) (2*k) d (C₁*exp (-(c*((j:ℝ)-i)))) (g i j x)) →
      (∀ j ≤ n, ∀ i < j, ∀ x, summed (q j) (g i j x) = L i j (Pi.single x 1)) →
      (∀ j ≤ n, ∀ i ≤ j, Decays (q j) (2*k) d (τ i j) (w i j)) →
      (∀ j ≤ n, ∀ i ≤ j, summed (q j) (w i j) = W i j) →
      (∀ j ≤ n, ∑ i ∈ range (j+1), τ i j ≤ T*exp (γ*((j:ℤ)-o).natAbs)) →
      (∀ j ≤ n, ‖solve M b j‖ ≤ S*exp (γ*((j:ℤ)-o).natAbs)) →
      (∀ j ≤ n, Shifts (hh j) (2*k) d' D (summed (q j) (v j)-total M L b W j)) →
      (∀ j ≤ n, C*(S+T)*exp (γ*((j:ℤ)-o).natAbs) ≤ D) →
      ∀ j t : ℕ, j+t ≤ n+1 →
        Represented (q := fun i => q (j+i)) (fun i => hh (j+i)) k 27 d' D t γ
          (C*(S+T)*exp (γ*((j:ℤ)-o).natAbs)) fun i => v (j+i) := by
  obtain ⟨C₂,hC₂,hweight⟩ := Decays.weighted (d := d') hd'
  have hr : 0 < 1-exp (-(c-γ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hc]))
  let R := Fintype.card I*(C₁*(1-exp (-(c-γ)))⁻¹)+1
  have hR : 0 < R := by unfold R; positivity
  refine ⟨max C₂ 1*R,by positivity,?_⟩
  intro A _ _ _ q hh k n D S T o M L b W v g w τ hk hS hT hv hg hg' hw hw' hτ ha hshift hD
    j₀ t ht i hi
  let j := j₀+i
  have hj : j ≤ n := by unfold j; omega
  let e := exp (γ*((j:ℤ)-o).natAbs)
  have he : 0 < e := Real.exp_pos _
  obtain ⟨f,hf,hf'⟩ := represent (J := j) (a := solve M b) (L := fun i => L i j)
    (W := fun i => W i j) (hd'.trans_le hd) hk (hg j hj) (hg' j hj) (hw j hj) (hw' j hj)
  have hsum : ∑ i ∈ range j, Fintype.card I*(C₁*exp (-(c*((j:ℝ)-i)))*‖solve M b i‖)+
      ∑ i ∈ range (j+1), τ i j ≤ R*(S+T)*e := by
    have h₁ := convolve hγ hc hS o j (a := fun i => ‖solve M b i‖)
      fun i hi => ha i (hi.le.trans hj)
    have h₂ : ∑ i ∈ range j, Fintype.card I*(C₁*exp (-(c*((j:ℝ)-i)))*‖solve M b i‖) =
        Fintype.card I*C₁*∑ i ∈ range j, exp (-(c*((j:ℝ)-i)))*‖solve M b i‖ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [h₂]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) (hτ j hj)).trans ?_
    have h₃ : 0 ≤ Fintype.card I*(C₁*(1-exp (-(c-γ)))⁻¹)*(T*e) := by positivity
    have h₄ : 0 ≤ S*e := by positivity
    unfold R
    linarith only [h₃,h₄]
  have hf₁ := hf.mono (k' := 2*k) le_rfl hd hsum
  have hmono : R*(S+T)*e ≤ max C₂ 1*R*(S+T)*e := by
    rw [mul_assoc (max C₂ 1),mul_assoc (max C₂ 1)]
    exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  refine ⟨hv j hj,f,hf₁.mono le_rfl le_rfl (hmono.trans (hD j hj)),?_,fun N => ?_⟩
  · refine Shifts.modulo ?_
    rw [hf']
    exact hshift j hj
  · refine (hweight hf₁ N).trans ?_
    have h₁ : (((j:ℤ)-o).natAbs:ℝ) ≤ ((j₀:ℤ)-o).natAbs+i := by
      exact_mod_cast (show ((j:ℤ)-o).natAbs ≤ ((j₀:ℤ)-o).natAbs+i by unfold j; omega)
    have h₂ : e ≤ exp (γ*((j₀:ℤ)-o).natAbs)*exp (γ*i) := by
      rw [← Real.exp_add,← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ hγ)
    calc
      _ = C₂*(R*(S+T))*e := by ring
      _ ≤ max C₂ 1*(R*(S+T))*(exp (γ*((j₀:ℤ)-o).natAbs)*exp (γ*i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) h₂ he.le
          (by positivity)
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple
