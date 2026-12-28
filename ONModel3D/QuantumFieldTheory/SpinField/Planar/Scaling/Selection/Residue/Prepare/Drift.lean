module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Slow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Uniform

/-! Drift without a global resolution. The inverse is fixed before
refining the visit. Select the displacement order only after the
local monomial has been found. The zero germ uses the stationary
letter estimates at order zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Asymptotics
open scoped Topology

variable {X κ : Type} [Fintype κ] {E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {h : X → κ → ℝ} {l : Filter ℕ}
    {x : ℕ → E} {w ε : ℕ → ℝ} {L : ℝ}
    (B Λ : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem drift [l.NeBot] [l.IsCountablyGenerated] (ht : l ≤ atTop)
    (ha : ∀ i, AnalyticAt ℝ (fun z => h z i) 0)
    (hZ : AnalyticAt ℝ S.Z 0) (hf : AnalyticAt ℝ S.f 0) (hf₀ : S.f 0 = 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hL : 0 < L) (hl : ∀ᶠ z in 𝓝 0, ‖h z‖ ≤ L * ‖S.f z‖ ∧ ‖S.f z‖ ≤ L * ‖h z‖)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ n, 0 < w n)
    (hnext : (fun n => w (n+1)) =O[l] w)
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop l → ∀ k : ℕ,
      Nonempty (Actual S h (map σ atTop) x w ε k B Λ)) :
    ∃ ψ : E → X, ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l (ψ ∘ x) w ε S.f c b := by
  classical
  by_cases hz : ∀ᶠ z in 𝓝 0, h z = 0
  · refine ⟨fun _ => 0,drift_of_refinement ?_⟩
    intro σ hσ
    obtain ⟨a⟩ := hvis σ hσ 0
    have he := a.slow hZ hdim hz (hw.mono_left hσ) hn (hnext.mono hσ)
    refine ⟨id,tendsto_id,1,one_pos,0,tendsto_const_nhds,hw.mono_left hσ,
      Eventually.of_forall (fun n => (hn n).le),Eventually.of_forall (fun _ => by simp),
      he.mono (fun _ h₁ h₂ => (h₁.not_ge h₂).elim),?_⟩
    intro η _
    exact ⟨0,Eventually.of_forall fun _ => by simp [hf₀]⟩
  have h₀ : h 0 = 0 := by
    have he := hl.self_of_nhds.1
    rwa [hf₀,norm_zero,mul_zero,norm_le_zero_iff] at he
  obtain ⟨σ,hσ⟩ := l.exists_seq_tendsto
  obtain ⟨a⟩ := hvis σ hσ 0
  obtain ⟨J,ψ,hJ,hd,hψ₀,hψ⟩ := a.inverse (hw.mono_left hσ) hZ hdim
  refine ⟨ψ,drift_of_refinement ?_⟩
  intro ρ hρ
  obtain ⟨a'⟩ := hvis ρ hρ 0
  have he := hd.continuousAt.tendsto.comp a'.near
  rw [hψ₀] at he
  obtain ⟨τ,hτ,ι,_,π,α,y,hπ,hπ₀,hα,hp,hy,hlift⟩ :=
    principalize (x := ψ ∘ x) ha h₀ hz (hρ.mono_right ht) (tendsto_map'_iff.mp he)
  have hs := hρ.comp hτ
  obtain ⟨u⟩ := hvis (ρ ∘ τ) hs α.degree
  exact ⟨τ,hτ,u.lifted hZ hf hf₀ hL hl hJ hd hψ₀ hψ (hw.mono_left hs) hn
    (hnext.mono hs) hπ hπ₀ hα (Nat.le_succ _) hp hy hlift⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
