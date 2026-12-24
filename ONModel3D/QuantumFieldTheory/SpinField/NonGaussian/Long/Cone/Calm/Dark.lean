module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Return
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Ahead

/-! The sites of the ball which are not light. They form a fixed set with small relative volume, so
their marks are paid by the estimate with the active vertex as start and by one Young inequality for
the clocks of the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- The sites of the ball which are not light. -/
def dark (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival) (v : ℕ) (ρ w : ℝ) : Set ↥S.box :=
  {x | x ∈ ball S v ρ ∧ x ∉ light ν S v ρ w}

/-- The mean marks of the active vertex on the ball. -/
theorem mark_total (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ), Fit ν p A M S v →
      ∑ x ∈ ball S v ρ, ENNReal.ofReal (∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x) ≤
        ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v)) * S.row v) := by
  obtain ⟨K,hK,hk⟩ := tide_ball (p := p) (A := A) (l := []) hν hp hp' hM hρ hA Windows.nil
  refine ⟨2*K,by positivity,fun S v h => ?_⟩
  have hq := h.ready.intact.nonneg
  have hr : 0 < S.row v := h.ready.row_pos
  have hb := amplitude_pos hν (2^v)
  have h₁ := hk S v h.ready h.pristine h.record fun x => ENNReal.ofReal (active v S x)
  have hm := measurable_ballClock S.q (ball S v ρ)
  rw [active_inflow hr,mul_one,List.map_nil,final_law S.graph hm,active_sum] at h₁
  have h₂ : ∑ z ∈ S.panel v, ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a z ≤
      ENNReal.ofReal (S.row v) * ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v))) := by
    have he : ∑ b, Adaptive.onPanel S v b * ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a b =
        ∑ z ∈ S.panel v, ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a z := by
      simp only [Adaptive.onPanel,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
    rw [he] at h₁
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h₁)
    rw [← mul_assoc,← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_mul]
  have h₃ : ∑ x ∈ ball S v ρ, ENNReal.ofReal (∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x) ≤
      2 * ∑ z ∈ S.panel v, ∫⁻ t, ballClock S.q (ball S v ρ) (t 0) ∂Marked.law S.graph S.q S.a z := by
    have e₁ (x : ↥S.box) : ENNReal.ofReal (∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x) =
        ∑ z ∈ S.panel v, ENNReal.ofReal (pairResponse S.graph S.q S.a z x) :=
      ENNReal.ofReal_sum_of_nonneg fun z _ => pairResponse_nonneg _ hq ..
    simp only [e₁]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (Finset.sum_le_sum fun x _ => pair_lintegral S.graph hq le_rfl S.a z x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum,← lintegral_finsetSum _ fun x _ =>
      (show Measurable fun t : History ↥S.box => S.q x - t 0 x by fun_prop).ennreal_ofReal]
    rfl
  refine h₃.trans ((mul_le_mul' le_rfl h₂).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul hr.le,show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- The relative volume of the sites which are not light. -/
theorem size_dark (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v) (w : ℝ),
      0 < w → (medium hν v S h.ready.intact.nonneg).size (dark ν S v ρ w) ≤ ENNReal.ofReal (K/w) := by
  obtain ⟨K,hK,hk⟩ := mark_total (p := p) (A := A) hν hp hp' hM hρ hA
  refine ⟨1+K,by positivity,fun S v h w hw => ?_⟩
  have hr : 0 < S.row v := h.ready.row_pos
  have hb := amplitude_pos hν (2^v)
  have hN : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  set N : ℝ := ((2:ℝ)^v)^3
  set b := amplitude ν (2^v)
  let α (x : ↥S.box) := response S.graph S.q S.a x
  let μ (x : ↥S.box) := ∑ z ∈ S.panel v, pairResponse S.graph S.q S.a z x
  have h₁ : (medium hν v S h.ready.intact.nonneg).size (dark ν S v ρ w) ≤ ∑ x ∈ ball S v ρ,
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

/-- The marks at the sites which are not light, after a prefix. -/
theorem dark_part (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} {φ : Space → ℝ} (hl : Windows l ρ)
    (hφ : Window φ ρ) {F ε : ℝ} (hF : 0 ≤ F) (hε : 0 < ε) : ∃ (w : ℝ) (v₀ : ℕ), 0 ≤ w ∧
      ∀ (S : Arrival) (v : ℕ) (h : Fit ν p A M S v), v₀ ≤ v → ∀ σ : ↥S.box → ℝ≥0∞,
        (∀ y, σ y ≤ ENNReal.ofReal F * Adaptive.onPanel S v y) →
        part S.graph σ (l.map (medium hν v S h.ready.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
          ((medium hν v S h.ready.intact.nonneg).mark φ) (fun x => ENNReal.ofReal (active v S x))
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
  refine ⟨w,v₀,hw.le,fun S v h hv σ hσ => ?_⟩
  have hq := h.ready.intact.nonneg
  have hr : 0 < S.row v := h.ready.row_pos
  let N := medium hν v S hq
  set τ : ↥S.box → ℝ≥0∞ := fun x => ENNReal.ofReal (active v S x)
  have hI : inflow S v τ = 1 := active_inflow hr
  set L : List (↥S.box → ℝ≥0∞) := l.map N.mark
  set D := dark ν S v ρ w
  let ψ : ↥S.box → ℝ≥0∞ := D.indicator (N.mark φ)
  have hψ (r : ↥S.box → ℝ) : lag ψ S.q r ≤ lag (N.mark φ) S.q r :=
    Finset.sum_le_sum fun y _ => mul_le_mul' (Set.indicator_le_self D (N.mark φ) y) le_rfl
  have hsingle (θ : ↥S.box → ℝ≥0∞) (r : ↥S.box → ℝ) : tally [θ] S.q r = lag θ S.q r := by
    simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have hmψ := measurable_lag ψ S.q
  have hmt := measurable_tally ((l ++ l ++ [φ]).map N.mark : List (↥S.box → ℝ≥0∞)) S.q
  have hpt (r : ↥S.box → ℝ) : tally (L ++ [ψ]) S.q r ≤ ENNReal.ofReal Q * lag ψ S.q r +
      ENNReal.ofReal Q⁻¹ * tally ((l ++ l ++ [φ]).map N.mark : List (↥S.box → ℝ≥0∞)) S.q r := by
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
    have e₃ : mass S.graph τ [] (leg S.graph σ) S.q ≤ ENNReal.ofReal F * 1 := by
      rw [← hI,inflow_load]
      exact load_scale S.graph hq hσ
    rw [mul_one] at e₃
    refine (mul_le_mul' le_rfl (mul_le_mul' (hk S v h w hw) e₃)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have g₂ : final S.graph τ [] σ (tally ((l ++ l ++ [φ]).map N.mark : List (↥S.box → ℝ≥0∞)) S.q) S.q ≤
      ENNReal.ofReal (F*K₁) := by
    have := (final_end S.graph (σ := τ) hq hmt hσ).trans
      (mul_le_mul' le_rfl (hk₁ S v h.ready h.pristine h.record τ))
    rwa [hI,mul_one,← ENNReal.ofReal_mul hF] at this
  calc _ = load S.graph σ (L ++ [ψ]) τ S.q := part_fixed S.graph hq D
    _ ≤ final S.graph σ [] τ (tally (L ++ [ψ]) S.q) S.q := by
        rw [final_total S.graph hq]
        exact List.single_le_sum (fun _ _ => zero_le) _
          (List.mem_map_of_mem (List.mem_permutations.mpr (List.Perm.refl _)))
    _ = final S.graph τ [] σ (tally (L ++ [ψ]) S.q) S.q := final_reverse S.graph (measurable_tally _ _)
    _ ≤ final S.graph τ [] σ (fun r => ENNReal.ofReal Q * lag ψ S.q r + ENNReal.ofReal Q⁻¹ *
          tally ((l ++ l ++ [φ]).map N.mark : List (↥S.box → ℝ≥0∞)) S.q r) S.q :=
        final_mono S.graph hq fun r _ _ => hpt r
    _ = ENNReal.ofReal Q * final S.graph τ [] σ (lag ψ S.q) S.q + ENNReal.ofReal Q⁻¹ *
          final S.graph τ [] σ (tally ((l ++ l ++ [φ]).map N.mark : List (↥S.box → ℝ≥0∞)) S.q) S.q := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
