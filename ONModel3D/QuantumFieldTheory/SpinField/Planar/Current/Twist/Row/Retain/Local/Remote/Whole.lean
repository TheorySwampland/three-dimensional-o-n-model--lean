module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.After
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Young

/-! Products of clocks and one maximal cell on the complete path.
Each estimate uses the same local tolerance for all the test windows
in the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Height.Wave (Space)
open Long.Cone.Order (Windows final tally measurable_tally tally_append final_scale)
open Long.Cone.Calm (final_small)
open Relative (duration duration_pos)
open Relative.Probe (base)
open NearLeg (width width_pos)
open Qualification (amplitude amplitude_pos)
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- Clocks on the complete path. -/
theorem clock_flow (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} (hl : Windows l ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v),
      l.length ≤ v → ∀ σ : S.I → ℝ≥0∞, final S.graph σ [] (onPanel S v)
        (tally (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞)) S.q) S.q ≤
          ENNReal.ofReal K * inflow S v σ := by
  obtain ⟨K,hK,hk⟩ := tally_row (p := p) hν hp hp' hM hρ hA hl
  refine ⟨K,hK,fun S v h hlv σ => ?_⟩
  rw [← inflow_scale S v σ hK]
  refine hk S v h.ready (h.power hν hp hp') hlv ((h.record.width v 0 rfl).trans_eq ?_) σ
  rw [pow_zero,Real.one_rpow,mul_one]

/-- One largest cell with clocks on the complete path. -/
theorem cell_flow (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ β : ℝ, 0 < β ∧ ∀ l, Windows l ρ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v i u : ℕ) (h : Fit ν p A M S v),
        2*l.length ≤ v → i + u = v → ∀ σ : S.I → ℝ≥0∞, final S.graph σ [] (onPanel S v)
          (fun s => cellMax S (base S.o v) i (5+u) s *
            tally (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞)) S.q s) S.q ≤
          ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v)) * ((2:ℝ)^u)^(-β)) * inflow S v σ := by
  obtain ⟨m,C,hm,hm',hC,hs⟩ := cell_moment (A := A) hν hp hp' hM
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let β : ℝ := ((3-p)*m-3)/m
  have hβ : 0 < β := div_pos (by linarith) hm₀
  have hβm : β*m = (3-p)*m-3 := div_mul_cancel₀ _ hm₀.ne'
  refine ⟨β,hβ,fun l hl => ?_⟩
  obtain ⟨K₂,hK₂,h₂⟩ := clock_flow (p := p) hν hp hp' hM hρ hA (hl.append hl)
  obtain ⟨K₁,hK₁,h₁⟩ := clock_flow (p := p) hν hp hp' hM hρ hA (l := []) (ρ := ρ) (by simp [Windows])
  refine ⟨K₂ + K₁ + A^m*(C*32^3),by positivity,fun S v i u h hlv hiu σ => ?_⟩
  have hq := h.ready.nonneg
  have hb := amplitude_pos hν (2^v)
  set N : ℝ := ((2:ℝ)^v)^3
  set b := amplitude ν (2^v)
  have hN : 0 < N := by positivity
  set L : List (S.I → ℝ≥0∞) := l.map (medium hν v S hq).mark
  set U : ℝ := (2:ℝ)^u
  have hU : 0 < U := by positivity
  set θ : ℝ := U^(-β)
  have hθ : 0 < θ := Real.rpow_pos_of_pos hU _
  have ht := measurable_tally L S.q
  have hc := measurable_cellMax S (base S.o v) i (5+u)
  let X : Reading S.I := fun s => ENNReal.ofReal (N*b)⁻¹ * cellMax S (base S.o v) i (5+u) s
  have hX : Measurable X := hc.const_mul _
  have hsm := final_small S.graph (σ := σ) (τ := onPanel S v) (q := S.q) ht hX
    (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top hm
  have e₁ : final S.graph σ [] (onPanel S v)
      (fun s => cellMax S (base S.o v) i (5+u) s * tally L S.q s) S.q =
      ENNReal.ofReal (N*b) * final S.graph σ [] (onPanel S v) (fun s => X s * tally L S.q s) S.q := by
    rw [← final_scale S.graph (X := fun s => X s * tally L S.q s) (hX.mul ht)]
    congr 1
    funext s
    simp only [X]
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one,one_mul]
  have g₁ : final S.graph σ [] (onPanel S v) (fun s => tally L S.q s * tally L S.q s) S.q ≤
      ENNReal.ofReal K₂ * inflow S v σ := by
    have := h₂ S v h (by rw [List.length_append]; omega) σ
    rw [List.map_append] at this
    simpa only [← tally_append] using this
  have g₂ : final S.graph σ [] (onPanel S v) (fun _ => 1) S.q ≤
      ENNReal.ofReal K₁ * inflow S v σ := by
    have he : (fun _ : S.I → ℝ => (1:ℝ≥0∞)) = tally ([] : List (S.I → ℝ≥0∞)) S.q := rfl
    rw [he]
    exact h₁ S v h (Nat.zero_le _) σ
  have g₃ : final S.graph σ [] (onPanel S v) (fun s => X s ^ m) S.q ≤
      ENNReal.ofReal (A^m*(C*32^3) * U^(-(β*m))) * inflow S v σ := by
    have hin := hs S v i (5+u) (σ := σ) (τ := onPanel S v) h (by omega)
      fun b hb => ite_eq_right hb
    have hsc : 0 < Relative.scale ν p m i := Relative.scale_pos hν p m i
    have e₂ : final S.graph σ [] (onPanel S v) (fun s => X s ^ m) S.q =
        ENNReal.ofReal ((N*b)⁻¹^m) * final S.graph σ [] (onPanel S v)
          (fun s => cellMax S (base S.o v) i (5+u) s ^ m) S.q := by
      rw [← final_scale S.graph (hc.pow_const m)]
      congr 1
      funext s
      simp only [X]
      rw [mul_pow,ENNReal.ofReal_pow (by positivity)]
    rw [e₂]
    refine (mul_le_mul' le_rfl hin).trans ?_
    rw [panel_total h.ready hM]
    have e₃ : ∑ a, σ a * (ENNReal.ofReal (32^3*N) * ENNReal.ofReal (C * Relative.scale ν p m i *
        ∑ x ∈ S.panel v, response S.graph S.q a x)) =
        ENNReal.ofReal (32^3*N*(C * Relative.scale ν p m i)) * inflow S v σ := by
      rw [← inflow_scale S v σ (by positivity)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    refine (mul_le_mul' le_rfl e₃.le).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hw := h.record.width i u hiu
    have hw₀ := (width_pos hν p i).le
    have hNi : N = ((2:ℝ)^i)^3 * U^3 := by simp only [N,U]; rw [← hiu,pow_add]; ring
    have hd : duration ν p i * (N*b)⁻¹ ≤ A * U^(p-3) := by
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),duration,hNi]
      calc ((2:ℝ)^i)^3 * width ν p i ≤ ((2:ℝ)^i)^3 * (A * U^p * b) := by gcongr
        _ = A * (U^(p-3) * U^3) * (((2:ℝ)^i)^3 * b) := by
          rw [← Real.rpow_natCast U 3,← Real.rpow_add hU]
          norm_num
          ring
        _ = _ := by ring
    have hd₀ : 0 ≤ duration ν p i * (N*b)⁻¹ := mul_nonneg (duration_pos hν p i).le (by positivity)
    have hpw := pow_le_pow_left₀ hd₀ hd m
    have he : (U^(p-3))^m * U^3 = U^(-(β*m)) := by
      rw [← Real.rpow_natCast U 3,← Real.rpow_mul_natCast hU.le,← Real.rpow_add hU,hβm]
      congr 1
      push_cast
      ring
    calc (N*b)⁻¹^m * (32^3*N*(C * Relative.scale ν p m i)) = (duration ν p i * (N*b)⁻¹)^m * (C*32^3) * U^3 := by
          rw [Relative.scale,mul_pow]
          nth_rewrite 2 [hNi]
          field_simp
      _ ≤ (A * U^(p-3))^m * (C*32^3) * U^3 := by gcongr
      _ = A^m*(C*32^3) * ((U^(p-3))^m * U^3) := by rw [mul_pow]; ring
      _ = _ := by rw [he]
  rw [e₁]
  refine (mul_le_mul' le_rfl (hsm.trans (add_le_add (add_le_add (mul_le_mul' le_rfl g₁)
    (mul_le_mul' le_rfl g₂)) (mul_le_mul' le_rfl g₃)))).trans (le_of_eq ?_)
  have ei : (ENNReal.ofReal θ ^ (m-1))⁻¹ = ENNReal.ofReal ((θ^(m-1))⁻¹) := by
    rw [← ENNReal.ofReal_pow hθ.le,ENNReal.ofReal_inv_of_pos (by positivity)]
  have et : (θ^(m-1))⁻¹ * U^(-(β*m)) = θ := by
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity),← pow_succ,show m-1+1 = m by omega,
      ← Real.rpow_mul_natCast hU.le]
    congr 1
    ring
  rw [ei]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul hθ.le,← ENNReal.ofReal_mul hθ.le,← ENNReal.ofReal_mul (by positivity),
    ← add_mul,← add_mul,← mul_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 2
  linear_combination (N*b*(A^m*(C*32^3))) * et

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
