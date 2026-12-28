module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Uniform

/-! One inverse serves for every visit. Compactness is used only after
the physical columns have been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Asymptotics
open scoped Topology

variable {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {h : X → H} {l : Filter ℕ}
    {x : ℕ → E} {w ε : ℕ → ℝ} {k : ℕ}

variable {κ : Type*} [Fintype κ] {ι : Type} [Fintype ι] [DecidableEq ι]
    {C : Reference.Cover κ ι h} [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    [CompleteSpace U] (B Λ : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] {L : ℝ}

theorem Resolution.drift [l.NeBot] [l.IsCountablyGenerated] (D : Resolution C)
    (hZ : AnalyticAt ℝ S.Z 0) (hf : AnalyticAt ℝ S.f 0) (hf₀ : S.f 0 = 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hL : 0 < L) (hl : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ L * ‖S.f x‖ ∧ ‖S.f x‖ ≤ L * ‖h x‖)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ n, 0 < w n)
    (hnext : (fun n => w (n+1)) =O[l] w)
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop l →
      Nonempty (Actual S h (map σ atTop) x w ε D.degree B Λ)) :
    ∃ ψ : E → X, ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l (ψ ∘ x) w ε S.f c b := by
  have h₀ : h 0 = 0 := by
    have he := hl.self_of_nhds.1
    rwa [hf₀, norm_zero, mul_zero, norm_le_zero_iff] at he
  obtain ⟨σ, hσ⟩ := l.exists_seq_tendsto
  obtain ⟨a⟩ := hvis σ hσ
  obtain ⟨J, ψ, hJ, hd, hz, hψ⟩ := a.inverse (hw.mono_left hσ) hZ hdim
  refine ⟨ψ, drift_of_refinement ?_⟩
  intro ρ hρ
  obtain ⟨a'⟩ := hvis ρ hρ
  have he := (hd.continuousAt.tendsto.comp a'.near)
  rw [hz] at he
  obtain ⟨τ, hτ, π, α, y, hπ, hπ₀, hα, hdeg, hp, hy, hlift⟩ :=
    D.lift (x := ψ ∘ x) (σ := ρ) h₀ (tendsto_map'_iff.mp he)
  have ht := hρ.comp hτ
  obtain ⟨a''⟩ := hvis (ρ ∘ τ) ht
  exact ⟨τ, hτ, a''.lifted hZ hf hf₀ hL hl hJ hd hz hψ (hw.mono_left ht) hn
    (hnext.mono ht) hπ hπ₀ hα (hdeg.trans (Nat.le_succ _)) hp hy hlift⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
