module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Short

/-! Count the passing children on one completed bridge by their actual
first arrivals. The power k₀⁴ is exactly the inverse square of
the short-wave amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open MeasureTheory Wave Budget
open scoped ENNReal Classical

variable {I : Type} {loc : I → Site} {s : Segment} {w : List I} {T : Finset I}
    {X : ℕ → ℝ} {δ η A K : ℝ} {k₀ k J N : ℕ} {L M : List Segment}

theorem short_count (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hs : s.long = false) (hA : 0 ≤ A) (hK : 0 ≤ K) (hKr : K*(2:ℝ)^s.u ≤ 2^s.v)
    {d : Site} (hp : ∀ i ∈ T, tile s.v (loc i) = d)
    (hi : Set.InjOn (fun i => tile s.u (loc i)) (T : Set I)) (ω : Table) (w : List I) :
    ∑ i ∈ T, Normal.law (fresh loc K A δ k₀ k (L ++ s::M) s ω w i) ≤
      ENNReal.ofReal (Normal.rate 2 1 1 (2*A) (2*K) * (k₀:ℝ)^4 * ((2:ℝ)^k₀)^2) := by
  let H := fun i => ∃ j ∈ w, enlarged K s.u (loc i) (loc j)
  let P := T.filter H
  let t := fun i => firstStep loc K s w (loc i)
  let x := fun i => center s.u (loc i)
  let y := fun i => point (position loc w (t i))
  let θ := 1/(k₀:ℝ)^2
  have hvalid := hL.valid s (by simp)
  have hv := hvalid.lt hk₀ hk
  have hlen : s.u + k₀ = s.v := by
    simp only [Segment.Valid,hs,Bool.false_eq_true,ite_false] at hvalid
    exact hvalid.1
  have hz (i) (h : i ∈ P) := Finset.mem_filter.mp h
  have hsep (i) (h : i ∈ P) (j) (h' : j ∈ P) (hne : i ≠ j) :
      1*(2:ℝ)^s.u ≤ dist (x i) (x j) := by
    rw [one_mul]
    exact distinct_centers (fun he => hne (hi (hz i h).1 (hz j h').1 he))
  have hball (i) (h : i ∈ P) : dist (x i) (midpoint s.v d) ≤ 2*(2:ℝ)^s.v := by
    rw [← hp i (hz i h).1]
    exact center_distance hv.le _
  have hy (i) (h : i ∈ P) : ‖y i-x i‖ ≤ 2*K*(2:ℝ)^s.u := hit_close (hz i h).2
  have he := before hL hk₀ hk hδ (by linarith only [hsm]) ω
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : 12*θ ≤ 1/10 := by unfold θ; linarith only [hδ,hsm]
  have ha := cost_nonneg hδ (by positivity : (0:ℝ) ≤ 1/(k₀:ℝ)^2)
    (if s.long then J else 0)
  have ha' : variationCost δ (1/(k₀:ℝ)^2) (if s.long then J else 0) ≤ 1 := by
    rw [variationCost,ite_eq_right (by simp [hs] : ¬s.long = true),pow_zero,mul_one]
    linarith only [hsm]
  have hc : Continuous (fderiv ℝ (height ω δ k₀ k L)) :=
    (continuous_fderiv_height δ k₀ k L).comp (continuous_const.prodMk continuous_id)
  rw [← Finset.sum_subset (show P ⊆ T from Finset.filter_subset _ _) (by
    intro i h h'
    have hh : fresh loc K A δ k₀ k (L ++ s::M) s ω w i = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun c hc' =>
        h' (Finset.mem_filter.mpr ⟨h,screen_hit (loc := loc) (K := K) (A := A)
          (s := s) (b := loc i) (w := w) (f := value δ k₀ k (L ++ s::M) s (Function.update ω s.v c))
          (l := slope δ k₀ k (L ++ s::M) s (Function.update ω s.v c) (center s.v (loc i))) hc'⟩)
    rw [hh,measure_empty])]
  have ht (i) (_ : i ∈ P) (j) (_ : j ∈ P) (h : t i = t j) : y i = y j :=
    congrArg (fun n => point (position loc w n)) h
  have hr : (2:ℝ)^s.v / 2^s.u = 2^k₀ := by rw [← hlen,pow_add]; field_simp
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show s.v ≠ 0 by omega)
  change s.v = n+1 at hn
  rw [hn] at he
  refine (Normal.count (E := fresh loc K A δ k₀ k (L ++ s::M) s ω w)
    he hc ha ha' hθ hθ' (by positivity : 0 ≤ 2*A) (by positivity : 0 ≤ 2*K)
    (by norm_num : (0:ℝ) ≤ 2) zero_lt_one (by positivity) (dyadic_le hv.le)
    (by rw [one_mul,hn] : (2:ℝ)^s.v ≤ 1*2^(n+1)) hsep hball hy ht ?_).trans_eq ?_
  · intro i hi' u hu j hj hjt
    rw [← hn]
    exact short_pass (b' := j) hL hk₀ hk hδ hsm hs hA hKr hu (hz j hj).2
      ((hp j (hz j hj).1).trans (hp i (hz i hi').1).symm) hjt
  · rw [hr]
    unfold θ
    congr 1
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
