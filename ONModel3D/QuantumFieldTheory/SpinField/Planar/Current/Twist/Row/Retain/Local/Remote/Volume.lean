module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Lamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Tide
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Dark

/-! Bound the volume of the dark part of the ball by the two
total estimates for the active endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Marks (lag measurable_lag)
open Height.Wave (Space)
open Long.Cone.State (Window)
open Long.Cone.Calm (pair_lintegral)
open Qualification (amplitude amplitude_pos)
open Long.Cone.Order hiding medium media active
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- The sites of the ball which are not light. -/
def dark (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival) (v : ℕ) (ρ w : ℝ) : Set S.I :=
  {x | x ∈ ball S v ρ ∧ x ∉ light ν S v ρ w}

/-- The mean marks of the active vertex on the ball. -/
theorem mark_total (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ), Fit ν p A M S v →
      ∑ x ∈ ball S v ρ, ENNReal.ofReal (∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x) ≤
        ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v)) * S.row v) := by
  obtain ⟨K,hK,hk⟩ := tide_ball (p := p) (A := A) (l := []) hν hp hp' hM hρ hA Windows.nil
  refine ⟨2*K,by positivity,fun S v h => ?_⟩
  have hq := h.ready.nonneg
  have hr : 0 < S.row v := h.ready.row_pos
  have hb := amplitude_pos hν (2^v)
  have h₁ := hk S v h (show ([] : List (Space → ℝ)).length+1 ≤ v from le_trans (by decide : 1 ≤ 3) h.three) fun x => ENNReal.ofReal (Arrival.active v S x)
  have hm := measurable_ballClock S.q (ball S v ρ)
  rw [active_inflow hr,mul_one,List.map_nil,final_law S.graph hm,active_sum] at h₁
  have h₂ : ∑ z ∈ S.panel v, ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a z ≤
      ENNReal.ofReal (S.row v) * ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v))) := by
    have he : ∑ b, Arrival.onPanel S v b * ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a b =
        ∑ z ∈ S.panel v, ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a z := by
      simp only [Arrival.onPanel,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    rw [he] at h₁
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h₁)
    rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_mul]
  have h₃ : ∑ x ∈ ball S v ρ, ENNReal.ofReal (∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x) ≤
      2 * ∑ z ∈ S.panel v, ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a z := by
    have e₁ (x : S.I) : ENNReal.ofReal (∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x) =
        ∑ z ∈ S.panel v, ENNReal.ofReal (pairResponse S.graph S.q S.a z x) :=
      ENNReal.ofReal_sum_of_nonneg fun z _ => pairResponse_nonneg _ hq ..
    simp only [e₁]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (Finset.sum_le_sum fun x _ => pair_lintegral S.graph hq le_rfl S.a z x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum,← lintegral_finsetSum _ fun x _ =>
      (show Measurable fun t : History S.I => S.q x - t 0 x by fun_prop).ennreal_ofReal]
    rfl
  refine h₃.trans ((mul_le_mul' le_rfl h₂).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul hr.le,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- The relative volume of the sites which are not light. -/
theorem size_dark (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v) (w : ℝ),
      0 < w → (medium hν v S h.ready.nonneg).size (dark ν S v ρ w) ≤ ENNReal.ofReal (K/w) := by
  obtain ⟨K,hK,hk⟩ := mark_total (p := p) (A := A) hν hp hp' hM hρ hA
  refine ⟨1+K,by positivity,fun S v h w hw => ?_⟩
  have hr : 0 < S.row v := h.ready.row_pos
  have hb := amplitude_pos hν (2^v)
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  set N : ℝ := ((2:ℝ)^v)^3
  set b := amplitude ν (2^v)
  let α (x : S.I) := response S.graph S.q S.a x
  let μ (x : S.I) := ∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x
  have h₁ : (medium hν v S h.ready.nonneg).size (dark ν S v ρ w) ≤ ∑ x ∈ ball S v ρ,
      (ENNReal.ofReal (1/(w*S.row v)) * ENNReal.ofReal (α x) +
        ENNReal.ofReal (1/(N*(w*(b*S.row v)))) * ENNReal.ofReal (μ x)) := by
    rw [Medium.size,← Finset.sum_subset (Finset.subset_univ (ball S v ρ)) fun x _ hx =>
      Set.indicator_of_notMem (fun hn : x ∈ dark ν S v ρ w => hx hn.1) _]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hd : x ∈ dark ν S v ρ w
    · rw [Set.indicator_of_mem hd]
      change ENNReal.ofReal (1/N) ≤ _
      by_cases h₂ : α x ≤ w*(S.row v/N)
      · have h₃ : w*(b*S.row v) < μ x := not_le.mp fun hn => hd.2 ⟨hx,h₂,hn⟩
        refine le_add_of_le_right ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_div_mul_eq_div,div_le_div_iff₀ hN (by positivity)]
        nlinarith
      · refine le_add_of_le_left ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]
        exact (le_of_eq (by ring)).trans (not_le.mp h₂).le
    · rw [Set.indicator_of_notMem hd]
      exact zero_le
  have h₂ : ∑ x ∈ ball S v ρ, ENNReal.ofReal (α x) ≤ ENNReal.ofReal (S.row v) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => response_nonneg ..]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg (ball_panel hρ S v)
      fun x _ _ => response_nonneg ..)
  refine h₁.trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul' le_rfl h₂) (mul_le_mul' le_rfl (hk S v h))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  change 1/(w*S.row v)*S.row v + 1/(N*(w*(b*S.row v)))*(K*(N*b)*S.row v) = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
