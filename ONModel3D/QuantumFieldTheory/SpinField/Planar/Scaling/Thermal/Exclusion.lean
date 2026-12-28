module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Dose

/-! Exclusion of low nonmagnetic charges by a single fixed ring, following
`xy-cft/uniqueness.md` (6)–(8). The thermal ratio and the pairing limits
are used on one realizing sequence. Auxiliary wall limits are allowed to
live on a finer filter. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

/-- The two-endpoint experiment for one putative low charge. In particular
the collar, cluster mass threshold, comparison costs and wall functions
are chosen before quantifying over the finite doses. -/
structure Test (Ω ι : Type*) [MeasurableSpace Ω] (T : ℕ → ℝ) (u : ℕ → ℕ) (d : ℝ) where
  l : Filter ι
  nonempty : l.NeBot
  j : ι → ℕ
  projects : Tendsto j l atTop
  B : ℕ
  belt : Belt Ω B 256
  trial : ι → Trial Ω
  cost : Cost
  charged : Charged l belt (u ∘ j) d trial
  dose : ∀ q > 0, Dose l j belt trial cost T u q

variable {Ω ι : Type*} [MeasurableSpace Ω] {T : ℕ → ℝ} {u : ℕ → ℕ} {d y γ : ℝ}

/-- The one-wall form of Do3. The disappearing end may depend on the
fixed dose. The threshold for seeing a small expectation may also vary. -/
def Test.Vanishes (p : Test Ω ι T u d) : Prop :=
  ∀ q > 0, ∃ e, Tendsto (reading p.belt p.trial T (u ∘ p.j) q e) p.l (𝓝 0)

/-- The lower bound at the shorter lattice length contradicts the cap
from the two windows at a suitably chosen fixed dose. -/
theorem Test.impossible (p : Test Ω ι T u d)
    (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hr : Ratio T u y) (hp : Positive betaChi T m) (hw : p.Vanishes) : False := by
  have := p.nonempty
  exact not_capped NonGaussian.Threshold.betaChi_pos hT m_antitoneOn hu hr hp
    (capped hT hu p.projects p.charged p.dose hw)

/-- The quantitative low-charge test implies the energy bound (8) for
each nontrivial character to which it applies. -/
theorem energy (hT : Tendsto T atTop atTop) (hu : Tendsto u atTop atTop)
    (hr : Ratio T u y) (hp : Positive betaChi T m) (hγ : 1 / 2 < γ)
    (hlow : d < 6 * γ → ∃ p : Test Ω ι T u d, p.Vanishes) :
    6 * γ ≤ d ∧ 3 < d := by
  have hd : 6 * γ ≤ d := by
    refine le_of_not_gt fun h => ?_
    obtain ⟨p, hw⟩ := hlow h
    exact p.impossible hT hu hr hp hw
  exact ⟨hd, lt_of_lt_of_le (by linarith only [hγ]) hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
