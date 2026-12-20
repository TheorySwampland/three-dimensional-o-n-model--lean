module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Pressure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Differentiate the two-sided logarithmic estimate at zero.
The argument applies to signed observations on the two replicas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {Q s n l : ℕ} {β : ℝ} {ρ : ProbabilityMeasure (Pair N)}

private theorem zero_of_log_bound (μ : Measure (Pair N)) [IsFiniteMeasure μ]
    (D : C(Pair N,ℝ))
    (h : ∀ᶠ t : ℝ in 𝓝 0, (∫ x, Real.log (1 + t*D x) ∂μ) ≤ 2*t^2) :
    (∫ x, D x ∂μ) = 0 := by
  let F (t : ℝ) (x : Pair N) := Real.log (1+t*D x)
  let G (t : ℝ) (x : Pair N) := D x / (1+t*D x)
  let S := {t : ℝ | |t| * ‖D‖ < 1/2}
  have hs : S ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt (continuous_id.abs.mul continuous_const) continuous_const).mem_nhds
      (by change |(0:ℝ)| * ‖D‖ < 1/2; norm_num)
  have hb (x : Pair N) : |D x| ≤ ‖D‖ :=
    (Real.norm_eq_abs _).symm.le.trans (D.norm_coe_le_norm x)
  have hl (t : ℝ) (ht : t ∈ S) (x : Pair N) : 1/2 < 1+t*D x := by
    have hz : |t*D x| < 1/2 := (abs_mul _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans_lt ht)
    linarith [(abs_lt.mp hz).1]
  have hp (t : ℝ) (ht : t ∈ S) (x : Pair N) : 0 < 1+t*D x :=
    lt_trans (by norm_num) (hl t ht x)
  have hc (t : ℝ) (ht : t ∈ S) : Continuous (F t) :=
    (continuous_const.add (continuous_const.mul D.continuous)).log fun x => (hp t ht x).ne'
  have hg (x : Pair N) (t : ℝ) (ht : t ∈ S) : ‖G t x‖ ≤ 2*‖D‖ := by
    unfold G
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp t ht x),div_le_iff₀ (hp t ht x)]
    exact (hb x).trans ((show ‖D‖ = (2*‖D‖)*(1/2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (hl t ht x).le (by positivity)))
  have hd (x : Pair N) (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun u => F u x) (G t x) t := by
    have he := (((hasDerivAt_id' t).mul_const (D x)).const_add (1:ℝ)).log (hp t ht x).ne'
    simpa only [F,G,one_mul] using he
  have h₀ : G 0 = D := by funext x; simp [G]
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := G)
    (bound := fun _ => 2*‖D‖) hs
    (Eventually.mono hs fun t ht => (hc t ht).aestronglyMeasurable)
    ((hc 0 (mem_of_mem_nhds hs)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (by rw [h₀]; exact D.continuous.aestronglyMeasurable)
    (Eventually.of_forall hg) (integrable_const _) (Eventually.of_forall hd)
  have hm : IsLocalMax (fun t : ℝ => (∫ x, F t x ∂μ) - 2*t^2) 0 := by
    filter_upwards [h] with t ht
    simpa only [F,zero_mul,add_zero,Real.log_one,integral_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,sub_zero,sub_nonpos] using ht
  have hx := hm.hasDerivAt_eq_zero (hi.2.sub (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul 2))
  simpa [h₀] using hx

theorem SurfaceBound.difference_zero (hs : SurfaceBound β ρ) (ht : Stationary ρ)
    (hQ : Q = 2^s) (hβ : 0 < β) (p : Fin n → Coord N Q) (q : Fin l → Coord N Q) :
    (∫ x, difference β (term β coord p) (term β coord q)
      (read Q 0 x) (read Q step x) ∂ρ.toMeasure) = 0 := by
  have hc := (continuous_difference β (term β coord p) (term β coord q)).comp
    ((continuous_read N Q 0).prodMk (continuous_read N Q step))
  exact zero_of_log_bound ρ.toMeasure ⟨_,hc⟩ (hs.log_bound ht hQ hβ p q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
