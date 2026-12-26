module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Layer.Posterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Result

/-! A conditional tensor on the past half-space, slow/subspace.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory ProbabilityTheory Finset Report Screen Table.Moment

variable {Ω I J : Type} [MeasurableSpace Ω] {f : Ω → ℝ}

theorem bounded (h : Tame f) : Bounded f := ⟨h.1, h.2⟩

theorem tame (h : Bounded f) : Tame f := ⟨h.meas, h.bound⟩

theorem continuous_bound [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (h : Continuous f) : Bounded f := by
  obtain ⟨C, hC⟩ := isCompact_range h |>.isBounded.exists_norm_le
  exact ⟨h.measurable, C, fun x => (Real.norm_eq_abs _).symm.le.trans (hC _ ⟨x, rfl⟩)⟩

/-- The table and the coordinates do not depend on the underlying point used to
condition their law. -/
def sample {U : I → Ω → ℝ} {F : J → Ω → ℝ} {H : Ω → ℝ}
    (hU : ∀ a, Bounded (U a)) (hF : ∀ k, Bounded (F k)) (hH : Bounded H) :
    Data Ω Ω I J where
  U _ s a := U a s
  F _ s k := F k s
  H _ := H
  hU a := (hU a).comp measurable_snd
  hF k := (hF k).comp measurable_snd
  hH := hH.comp measurable_snd

variable [Fintype I] [Fintype J] {U : I → Ω → ℝ} {F : J → Ω → ℝ}

/-- Squared length of the conditional tensor with centred coarse coordinates. -/
def energy (κ : Kernel Ω Ω) (U : I → Ω → ℝ) (F : J → Ω → ℝ) (c : ℕ) (p : Ω) : ℝ :=
  ∑ v : Fin c → I, ∑ y, (∫ s, (∏ a, (U (v a) s - ∫ t, U (v a) t ∂κ p)) * F y s ∂κ p) ^ 2

theorem energy_nonneg (κ : Kernel Ω Ω) (U : I → Ω → ℝ) (F : J → Ω → ℝ) (c : ℕ) (p : Ω) :
    0 ≤ energy κ U F c p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem moment_eq_energy (κ : Kernel Ω Ω) {H : Ω → ℝ}
    (hU : ∀ a, Bounded (U a)) (hF : ∀ k, Bounded (F k)) (hH : Bounded H) (c : ℕ) :
    (sample hU hF hH).moment κ c = energy κ U F c := by
  funext p
  rw [Data.moment_eq]
  rfl

theorem energy_bounded (κ : Kernel Ω Ω) [IsMarkovKernel κ]
    (hU : ∀ a, Bounded (U a)) (hF : ∀ k, Bounded (F k)) (c : ℕ) :
    Bounded (energy κ U F c) := by
  rw [← moment_eq_energy κ hU hF (.const 0)]
  exact Data.moment_bounded _ _ _

variable {N : ℕ+} (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ)

/-- The regular conditional law given the spins on and behind the mirror,
viewed as a kernel on the ambient Borel space. -/
def draw : Kernel (SpinConfiguration N) (SpinConfiguration N) :=
  (condExpKernel ν.toMeasure (past N p)).comap id (measurable_id'' (past_le p))

instance draw_markov : IsMarkovKernel (draw ν p) := by unfold draw; infer_instance

theorem draw_past : Past (past N p) ν.toMeasure (draw ν p) := past_mirror ν p

theorem predict_draw {G : SpinConfiguration N → ℝ} (hG : Bounded G) :
    condExp (past N p) ν.toMeasure G =ᵐ[ν.toMeasure] fun σ => ∫ τ, G τ ∂draw ν p σ :=
  condExp_ae_eq_integral_condExpKernel (past_le p) (hG.integrable _)

theorem integral_draw {G : SpinConfiguration N → ℝ} (hG : Bounded G) :
    (∫ σ, ∫ τ, G τ ∂draw ν p σ ∂ν.toMeasure) = ∫ σ, G σ ∂ν.toMeasure :=
  (integral_congr_ae (predict_draw ν p hG).symm).trans (integral_condExp (past_le p))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
