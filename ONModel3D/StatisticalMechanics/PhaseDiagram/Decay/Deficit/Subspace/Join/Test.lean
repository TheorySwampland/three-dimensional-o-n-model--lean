module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Join.Mix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Coarse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Restore

/-! The output of screening a complete coarse frame at a single mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Terminal Report

variable {N : ℕ+} {β A ε b D δ : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k K a d m : ℕ} {p : ℤ} {M : Mesh A R r p ε} {P : Basis M k b}
    {S : Finset Site} {T : Protocol ↥S K} {step : ↥S × Fin m ≃ Fin K}
    {ζ : Record K → SpinConfiguration N → ℝ}

/-- The test supplied by screening the coarse frame, retaining exactly the
averaged pair estimate required for the history transfer. -/
def Tested (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (P : Basis M k b)
    (T : Protocol ↥S K) (a d : ℕ) (δ : ℝ) : Prop :=
  let q := signal i j S
  ∃ ζ : Record K → SpinConfiguration N → ℝ,
    (∀ ξ σ, ζ ξ σ = 0 ∨ ζ ξ σ = 1) ∧ (∀ ξ, Measurable[past N p] (ζ ξ)) ∧
    (∀ σ, Known d fun ξ => ζ ξ σ) ∧
    T.total q ν.toMeasure (fun ξ σ => 1 - ζ ξ σ) ≤ Real.exp (-(r:ℝ)^δ) ∧
    ∀ ξ, ∀ l : ℕ, a ≤ l → l ≤ d → OverlapTest T q ν.toMeasure ζ l ξ
      (predict i j ν R P.onSites p)
      (fun v => current T q ν l ξ (coarse i j ν R P.onSites v)) r

theorem screened (h : Setting β ν i j) (ht : Short T step D R r p a d)
    (hz : ∀ ξ σ, ζ ξ σ = 0 ∨ ζ ξ σ = 1)
    (hm : ∀ ξ, Measurable[past N p] (ζ ξ)) (hk : ∀ σ, Known d fun ξ => ζ ξ σ) :
    Screened T (signal i j S) (past N p) d ζ := by
  refine ⟨⟨fun ξ => (hm ξ).mono (Screen.past_le _) le_rfl, ?_, ?_⟩,
    Screen.signal_bounded h _, ?_, fun e he => Screen.signal_past _ (ht.behind e he), hm, hk⟩
  · intro ξ σ
    rcases hz ξ σ with h | h <;> simp [h]
  · intro ξ σ
    rcases hz ξ σ with h | h <;> simp [h]
  · rcases ht.span with h | ⟨l, s, _, h, _, _⟩ <;> omega

theorem Basis.predict_eq (P : Basis M k b) (v : P.Index) :
    predict i j ν R P.onSites p v =ᵐ[ν.toMeasure]
      fun σ => ∫ τ, P.reading (signalAt i j ν R) v τ ∂draw ν p σ := by
  rw [predict, P.coarse_eq]
  exact predict_draw ν p (P.reading_bounded (signal_bound i j ν R) v)

theorem double_failure (hr : 2 ≤ r) (B : ℝ) :
    (r:ℝ)^(-(B+1)) + (r:ℝ)^(-(B+1)) ≤ (r:ℝ)^(-B) := by
  have hr₁ : (0:ℝ) < r := by positivity
  have hr₂ : (2:ℝ) ≤ r := by exact_mod_cast hr
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hr₂ (by positivity)).trans_eq ?_
  rw [mul_comm, ← Real.rpow_add_one hr₁.ne', show -(B+1)+1 = -B by ring]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
