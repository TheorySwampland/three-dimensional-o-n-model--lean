module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Near
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Dark

/-! The dark part of the ball has small volume by the two total
estimates for the active endpoint. Reversing the last marked path
controls its visits after an arbitrary fixed prefix. -/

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

/-- The marks at the sites which are not light, after a prefix. -/
theorem dark_part (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} {φ : Space → ℝ} (hl : Windows l ρ)
    (hφ : Window φ ρ) {F ε : ℝ} (hF : 0 ≤ F) (hε : 0 < ε) : ∃ (w : ℝ) (v₀ : ℕ), 0 ≤ w ∧
      ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v), v₀ ≤ v → ∀ σ : S.I → ℝ≥0∞,
        (∀ y, σ y ≤ ENNReal.ofReal F * Arrival.onPanel S v y) →
        part S.graph σ (l.map (medium hν v S h.ready.nonneg).mark : List (S.I → ℝ≥0∞))
          ((medium hν v S h.ready.nonneg).mark φ) (fun x => ENNReal.ofReal (Arrival.active v S x))
            (fun _ => dark ν S v ρ w) S.q ≤ ENNReal.ofReal ε := by
  obtain ⟨K,hK,hk⟩ := size_dark (p := p) (A := A) hν hp hp' hM hρ hA
  obtain ⟨K₁,hK₁,hk₁⟩ := clock_flow (p := p) (l := l ++ l ++ [φ]) hν hp hp' hM hρ hA
    ((hl.append hl).append (Windows.single hφ))
  let Q : ℝ := 3*F*K₁/ε + 1
  have hQ : 0 < Q := by positivity
  obtain ⟨C,v₀,hC,hc⟩ := settle (p := p) (A := A) (B₀ := F) hν hp hp' hM hρ hA Windows.nil hφ hF
    (show 0 < ε/(3*Q) by positivity)
  let w : ℝ := 3*Q*C*F*K/ε + 1
  have hw : 0 < w := by positivity
  refine ⟨w,max v₀ (2*l.length+1),hw.le,fun S v h hv σ hσ => ?_⟩
  obtain ⟨hv,hvl⟩ := max_le_iff.mp hv
  have hq := h.ready.nonneg
  have hr : 0 < S.row v := h.ready.row_pos
  let N := medium hν v S hq
  set τ : S.I → ℝ≥0∞ := fun x => ENNReal.ofReal (Arrival.active v S x)
  have hI : inflow S v τ = 1 := active_inflow hr
  set L : List (S.I → ℝ≥0∞) := l.map N.mark
  set D := dark ν S v ρ w
  let ψ : S.I → ℝ≥0∞ := D.indicator (N.mark φ)
  have hψ (r : S.I → ℝ) : lag ψ S.q r ≤ lag (N.mark φ) S.q r :=
    Finset.sum_le_sum fun y _ => mul_le_mul' (Set.indicator_le_self D (N.mark φ) y) le_rfl
  have hsingle (θ : S.I → ℝ≥0∞) (r : S.I → ℝ) : tally [θ] S.q r = lag θ S.q r := by
    simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have hmψ := measurable_lag ψ S.q
  have hmt := measurable_tally ((l ++ l ++ [φ]).map N.mark : List (S.I → ℝ≥0∞)) S.q
  have hpt (r : S.I → ℝ) : tally (L ++ [ψ]) S.q r ≤ ENNReal.ofReal Q * lag ψ S.q r +
      ENNReal.ofReal Q⁻¹ * tally ((l ++ l ++ [φ]).map N.mark : List (S.I → ℝ≥0∞)) S.q r := by
    rw [List.map_append,List.map_append,tally_append,tally_append,tally_append,hsingle,List.map_cons,
      List.map_nil,hsingle]
    change tally L S.q r * lag ψ S.q r ≤ _ + _ * (tally L S.q r * tally L S.q r * lag (N.mark φ) S.q r)
    set t := tally L S.q r
    rcases le_total t (ENNReal.ofReal Q) with ht | ht
    · exact le_add_of_le_left (mul_le_mul' ht le_rfl)
    · refine le_add_of_le_right ?_
      have h₁ : 1 ≤ ENNReal.ofReal Q⁻¹ * t := by
        refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl ht)
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hQ).le,inv_mul_cancel₀ hQ.ne',ENNReal.ofReal_one]
      calc t * lag ψ S.q r ≤ (ENNReal.ofReal Q⁻¹ * t) * (t * lag (N.mark φ) S.q r) := by
            rw [← one_mul (t * lag ψ S.q r)]
            exact mul_le_mul' h₁ (mul_le_mul' le_rfl (hψ r))
        _ = _ := by ring
  -- one mark in the small set, from the active vertex
  have g₁ : final S.graph τ [] σ (lag ψ S.q) S.q ≤
      ENNReal.ofReal (ε/(3*Q)) + ENNReal.ofReal (C*(K/w)*F) := by
    have e₁ : final S.graph τ [] σ (lag ψ S.q) S.q = part S.graph τ [] (N.mark φ) σ (fun _ => D) S.q := by
      rw [part_fixed S.graph hq,List.nil_append,show lag ψ S.q = tally [ψ] S.q from
        funext fun r => (hsingle ψ r).symm,final_total S.graph hq]
      simp [ψ,List.permutations]
    have e₂ := hc S v h hv τ σ hσ (fun _ => D) (fun _ => MeasurableSet.const _) fun _ x hx => hx.1
    rw [List.map_nil,hI,mul_one,mass_scale S.graph (measurable_leg S.graph σ)] at e₂
    rw [e₁]
    refine e₂.trans (add_le_add le_rfl ?_)
    have e₃ : Long.Cone.Order.mass S.graph τ [] (leg S.graph σ) S.q ≤ ENNReal.ofReal F * 1 := by
      rw [← hI,inflow_load S v τ hq]
      exact load_scale S.graph hq hσ
    rw [mul_one] at e₃
    refine (mul_le_mul' le_rfl (mul_le_mul' (hk S v h w hw) e₃)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have g₂ : final S.graph τ [] σ (tally ((l ++ l ++ [φ]).map N.mark : List (S.I → ℝ≥0∞)) S.q) S.q ≤
      ENNReal.ofReal (F*K₁) := by
    have := (Long.Cone.Calm.final_end S.graph (σ := τ) hq hmt hσ).trans
      (mul_le_mul' le_rfl (hk₁ S v h (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) τ))
    rwa [hI,mul_one,← ENNReal.ofReal_mul hF] at this
  calc _ = load S.graph σ (L ++ [ψ]) τ S.q := part_fixed S.graph hq D
    _ ≤ final S.graph σ [] τ (tally (L ++ [ψ]) S.q) S.q := by
        rw [final_total S.graph hq]
        exact List.single_le_sum (fun _ _ => zero_le) _
          (List.mem_map_of_mem (List.mem_permutations.mpr (List.Perm.refl _)))
    _ = final S.graph τ [] σ (tally (L ++ [ψ]) S.q) S.q := final_reverse S.graph (measurable_tally _ _)
    _ ≤ final S.graph τ [] σ (fun r => ENNReal.ofReal Q * lag ψ S.q r + ENNReal.ofReal Q⁻¹ *
          tally ((l ++ l ++ [φ]).map N.mark : List (S.I → ℝ≥0∞)) S.q r) S.q :=
        final_mono S.graph hq fun r _ _ => hpt r
    _ = ENNReal.ofReal Q * final S.graph τ [] σ (lag ψ S.q) S.q + ENNReal.ofReal Q⁻¹ *
          final S.graph τ [] σ (tally ((l ++ l ++ [φ]).map N.mark : List (S.I → ℝ≥0∞)) S.q) S.q := by
        rw [final_add S.graph (X := fun r => ENNReal.ofReal Q * lag ψ S.q r) (hmψ.const_mul _),
          final_scale S.graph hmψ,final_scale S.graph hmt]
    _ ≤ ENNReal.ofReal Q * (ENNReal.ofReal (ε/(3*Q)) + ENNReal.ofReal (C*(K/w)*F)) +
          ENNReal.ofReal Q⁻¹ * ENNReal.ofReal (F*K₁) :=
        add_le_add (mul_le_mul' le_rfl g₁) (mul_le_mul' le_rfl g₂)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hQ.le,
          ← ENNReal.ofReal_mul (inv_pos.mpr hQ).le,← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have k₁ : Q*(ε/(3*Q)) = ε/3 := by field_simp
        have k₂ : Q*(C*(K/w)*F) ≤ ε/3 := by
          rw [show Q*(C*(K/w)*F) = Q*C*F*K/w by ring,div_le_iff₀ hw]
          have : ε/3*w = Q*C*F*K + ε/3 := by simp only [w]; field_simp
          rw [this]
          linarith
        have k₃ : Q⁻¹*(F*K₁) ≤ ε/3 := by
          rw [inv_mul_le_iff₀ hQ]
          have : Q*(ε/3) = F*K₁ + ε/3 := by simp only [Q]; field_simp
          rw [this]
          linarith
        rw [mul_add,k₁]
        linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
