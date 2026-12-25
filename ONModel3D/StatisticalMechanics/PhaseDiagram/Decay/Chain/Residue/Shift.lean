module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Place

/-! A small shift of one of two separated words along a coordinate axis or a face diagonal
changes the mean little. The reflected form of `V ^ l * (1 - V)` is at most `1 / (l + 1)`, so
the change is at most the shift divided by the distance of the words, item 10 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_continuous complex_nonneg)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {A B : Set Site}
  {Φ Q : SpinConfiguration N → ℂ} {k : ℤ} {n : Normal} {R : ℕ}

theorem form_one (F G : SpinConfiguration N → ℂ) (l : ℕ) :
    form ν n k 1 l 1 F G = across ν n (k - l) F G - across ν n (k - (l + 1 : ℕ)) F G := by
  simp [form,Finset.sum_range_succ]
  ring

theorem form_one_le (hr : IsReflectionPositiveState ν.toMeasure) (hB : B.Finite)
    (hBs : ∀ x ∈ B, k ≤ n.ht x) (hQ : Continuous Q) (hQl : ∀ σ τ, Set.EqOn σ τ B → Q σ = Q τ)
    (l : ℕ) : form ν n k 1 l 1 Q Q ≤ echo ν n k Q / ((l:ℝ) + 1) := by
  obtain ⟨μ,hμ⟩ := echo_moments (n := n) hr hB hBs hQ hQl
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun s : Set.Icc (0:ℝ) 1 => f s)
      (μ : Measure (Set.Icc (0:ℝ) 1)) :=
    (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 := hμ 0
  simp only [pow_zero,Nat.cast_zero,sub_zero] at h0
  rw [form_one,← echo_eq,← echo_eq,← hμ,← hμ,← h0,
    ← integral_sub (hi (fun s => s ^ l) (by fun_prop)) (hi (fun s => s ^ (l+1)) (by fun_prop)),
    ← integral_div]
  refine integral_mono (hi (fun s => s ^ l - s ^ (l+1)) (by fun_prop))
    (hi (fun _ => 1 / ((l:ℝ) + 1)) continuous_const) fun s => ?_
  have h1 := s.2.1
  have h2 := s.2.2
  have h3 := power_le (x := 1 - (s:ℝ)) (by linarith) (by linarith) (l := 1) le_rfl l
  rw [pow_one,sub_sub_cancel] at h3
  calc (s:ℝ) ^ l - (s:ℝ) ^ (l+1) = (1 - s) * (s:ℝ) ^ l := by ring
    _ ≤ _ := h3
    _ = _ := (one_div _).symm

/-- One step far from the plane. -/
theorem step_bound (hr : IsReflectionPositiveState ν.toMeasure) (hA : A.Finite)
    (hAs : ∀ x ∈ A, n.ht x ≤ k) (hΦ : Continuous Φ) (hΦl : ∀ σ τ, Set.EqOn σ τ A → Φ σ = Φ τ)
    (hB : B.Finite) (hBs : ∀ x ∈ B, k ≤ n.ht x) (hQ : Continuous Q)
    (hQl : ∀ σ τ, Set.EqOn σ τ B → Q σ = Q τ) {M : ℝ} (hM : echo ν n k Φ ≤ M)
    (hM' : echo ν n k Q ≤ M) {l : ℕ} (hl : 1 ≤ l) :
    |pairing ν Φ Q ((l:ℤ) • n.v) - pairing ν Φ Q (((l + 1 : ℕ) : ℤ) • n.v)| ≤ M / ((l:ℝ) + 1) := by
  have hF : Continuous fun σ : SpinConfiguration N => Φ (σ ∘ n.mirror k) :=
    complex_continuous hΦ n k
  have hG : Continuous fun σ : SpinConfiguration N => conj (Q σ) :=
    Complex.continuous_conj.comp hQ
  have hA' : ∀ x ∈ n.mirror k '' A, k ≤ n.ht x := by
    rintro _ ⟨x,hx,rfl⟩
    have := hAs x hx
    rw [n.ht_mirror]
    omega
  have hFl : ∀ σ τ : SpinConfiguration N, Set.EqOn σ τ (n.mirror k '' A) →
      Φ (σ ∘ n.mirror k) = Φ (τ ∘ n.mirror k) :=
    fun σ τ h => hΦl _ _ fun x hx => h ⟨x,hx,rfl⟩
  have hGl : ∀ σ τ : SpinConfiguration N, Set.EqOn σ τ B → conj (Q σ) = conj (Q τ) :=
    fun σ τ h => by rw [hQl σ τ h]
  have h1 := form_sq_le hr (hA.image _) hA' hF hFl hB hBs hG hGl 1 hl 1
  have h2 := form_one_le hr (hA.image _) hA' hF hFl l
  have h3 := form_one_le hr hB hBs hG hGl l
  rw [echo_mirror] at h2
  rw [echo_conj] at h3
  have hl0 : (0:ℝ) < (l:ℝ) + 1 := by positivity
  have h4 := (form_bound hr (hA.image _) hA' hF hFl 1 hl 1).1
  have h5 := (form_bound hr hB hBs hG hGl 1 hl 1).1
  have hM0 : 0 ≤ M := by
    have h6 := complex_nonneg hr n hB (.inr hBs) hQ hQl
    exact (show 0 ≤ echo ν n k Q from h6).trans hM'
  rw [pairing_across hr hΦ hQ,pairing_across hr hΦ hQ,← form_one]
  refine abs_le_of_sq_le_sq (h1.trans ?_) (by positivity)
  rw [sq]
  exact mul_le_mul (h2.trans (by gcongr)) (h3.trans (by gcongr)) h5 (by positivity)

theorem steps_bound (hr : IsReflectionPositiveState ν.toMeasure) (hA : A.Finite)
    (hAs : ∀ x ∈ A, n.ht x ≤ k) (hΦ : Continuous Φ) (hΦl : ∀ σ τ, Set.EqOn σ τ A → Φ σ = Φ τ)
    (hB : B.Finite) (hBs : ∀ x ∈ B, k ≤ n.ht x) (hQ : Continuous Q)
    (hQl : ∀ σ τ, Set.EqOn σ τ B → Q σ = Q τ) {M : ℝ} (hM : echo ν n k Φ ≤ M)
    (hM' : echo ν n k Q ≤ M) (hM0 : 0 ≤ M) {l : ℕ} (hl : 1 ≤ l) (s : ℕ) :
    |pairing ν Φ Q ((l:ℤ) • n.v) - pairing ν Φ Q (((l + s : ℕ) : ℤ) • n.v)| ≤
      s * (M / ((l:ℝ) + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := step_bound hr hA hAs hΦ hΦl hB hBs hQ hQl hM hM' (l := l + s) (by omega)
    have h2 : M / (((l + s : ℕ) : ℝ) + 1) ≤ M / ((l:ℝ) + 1) := by
      gcongr
      exact Nat.le_add_right l s
    have h3 := (abs_sub_le _ _ _).trans (add_le_add ih (h1.trans h2))
    refine h3.trans_eq ?_
    push_cast
    ring

/-- The mean of two words, the second one moved. -/
theorem pairing_value (V W : List Atom) (a : Site) :
    pairing ν (value i j ν R V) (value i j ν R W) a =
      mean i j ν R (V ++ W.map (Atom.push (a + ·))) := by
  simp only [pairing,mean,value_append,value_push]

theorem mean_push (ht : IsTranslationInvariant ν) (W : List Atom) (a : Site) :
    mean i j ν R (W.map (Atom.push (a + ·))) = mean i j ν R W := by
  have hc := Complex.continuous_re.comp (continuous_value i j ν R W)
  have h1 := integral_push (ν := ν) (θ := (a + ·)) (ht a) hc
  have hi (A : List Atom) : (∫ σ, value i j ν R A σ ∂ν.toMeasure).re =
      ∫ σ, (value i j ν R A σ).re ∂ν.toMeasure := (integral_re (integrable_value _ _ _ _ _)).symm
  rw [mean,mean,hi,hi]
  simpa only [value_push,Function.comp_apply] using h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
