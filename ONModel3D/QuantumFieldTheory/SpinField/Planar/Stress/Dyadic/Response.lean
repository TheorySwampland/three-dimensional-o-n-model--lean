module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Moving

/-!
# True lattice responses in a given cubic polarization

The local assumptions concern the unscaled true stress on its actual
support and its change at adjacent lengths. The calibration is the one
used for the full lattice limits. Only its coefficient is extended to
locally integrable probes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory
open scoped Topology

/-- Projection of the true stress in the units of the chosen reference. -/
def responseCoefficient (D : Calibration) (p : Part) (Y : ℕ → Observable) (n : ℕ) : ℝ :=
  integrableCoefficient (D.coefficient p) (responseTemplate Y n)

/-- Subtract the leading coefficient before multiplying back by the
physical cell factor. -/
def responseResidual (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (p : Part) (Y : ℕ → Observable) (n : ℕ) : Observable :=
  responseTemplate Y n -
    responseCoefficient D p Y n • template Δ B z (D.base p) (polarization p)

/-- The original observables `Y n` include the cell intensity. The
comparison at lengths `n,m` therefore contains the cubic volume ratio. -/
def TrueResponse (p : Part) (Y : ℕ → Observable) : Prop :=
  ∃ (h : ℕ → ℝ) (a δ A b : ℝ), ReportScaleBound h a δ ∧
    Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop ∧ 0 < A ∧ 0 ≤ b ∧
    (∀ᶠ n in atTop, IntegrableProbe p (Y n) ∧
      DependsOn (Y n) (box (reportRadius h A b n) : Set Site)) ∧
    (∃ C q : ℝ, 0 < C ∧ ∀ᶠ n in atTop, h n ^ 3 * prediction (Y n) (reportRadius h A b n) ≤
      C * (1 + Real.log (1 / h n)) ^ q) ∧
    (∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
      prediction (Y m - ((m : ℝ) / n) ^ 3 • Y n) m ≤ C * h n ^ ε)

variable {p : Part} {Y : ℕ → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Δ B ε C : ℝ} {z : Spacing → Spacing} {D : Calibration}

/-- The concrete two-floor schedule fits the logarithmic hypotheses. -/
theorem TrueResponse.of_reportScale {α κ A b : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1) (hA : 0 < A) (hb : 0 ≤ b)
    (hlocal : ∀ᶠ n in atTop, IntegrableProbe p (Y n) ∧
      DependsOn (Y n) (box (reportRadius (reportScale α κ) A b n) : Set Site))
    (hstart : ∃ C q : ℝ, 0 < C ∧ ∀ᶠ n in atTop, reportScale α κ n ^ 3 *
      prediction (Y n) (reportRadius (reportScale α κ) A b n) ≤
      C * (1 + Real.log (1 / reportScale α κ n)) ^ q)
    (hstep : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      n ≤ m → m ≤ 2 * n → prediction (Y m - ((m : ℝ) / n) ^ 3 • Y n) m ≤
        C * reportScale α κ n ^ ε) :
    TrueResponse p Y :=
  ⟨_, _, _, _, _, reportScale_bound hα hκ, tendsto_reportScale_length hα hκ hδ,
    hA, hb, hlocal, hstart, hstep⟩

/-- Both the dual bound and the elimination extend from the finite
comparison on bounded probes. Their constants are unchanged by truncation. -/
theorem integrable_estimates (hcal : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ p ε C) (hm : MeterBound ν Δ p ε)
    (hp : PredictionComparison (Admissible p)) :
    HasDualBound (IntegrableProbe p) (integrableCoefficient (D.coefficient p)) (D.factor p) ∧
    UniformElimination (IntegrableProbe p) (integrableCoefficient (D.coefficient p))
      (template Δ B z (D.base p) (polarization p)) ε (ε / 2) := by
  have hmove := hcal.moving_comparison hε hf hm
  have hd := HasDualBound.of_movingComparison hcal hε.le hm hp hmove
  obtain ⟨_, _, hcal⟩ := hcal
  exact ⟨hd.extend (hcal p).1,
    (UniformElimination.of_movingComparison hmove).extend hd (hcal p).1 (template_bounded ..)⟩

namespace TrueResponse

theorem integrable (h : TrueResponse p Y) :
    ∀ᶠ n in atTop, IntegrableProbe p (Y n) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hY, _⟩ := h
  exact hY.mono fun _ hn => hn.1

theorem normalized (h : TrueResponse p Y) :
    ∀ᶠ n in atTop, IntegrableProbe p (responseTemplate Y n) :=
  h.integrable.mono fun _ hn => hn.smul _

theorem inside (h : TrueResponse p Y) :
    ∀ᶠ n in atTop, DependsOn (Y n) (box n : Set Site) := by
  obtain ⟨_, _, _, _, _, hh, ht, hA, hb, hY, _⟩ := h
  filter_upwards [hY, hh.radius_fits hA hb ht 1 one_pos] with n hn hn'
  exact dependsOn_box_mono (by simpa using hn') hn.2

theorem support (h : TrueResponse p Y) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, DependsOn (Y n) (box (⌊ρ * n⌋₊ - 1) : Set Site) := by
  obtain ⟨_, _, _, _, _, hh, ht, hA, hb, hY, _⟩ := h
  filter_upwards [hY, hh.radius_fits hA hb ht 2 hρ] with n hn hn'
  exact dependsOn_box_mono (by omega) hn.2

theorem residual_integrable (h : TrueResponse p Y) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) :
    ∀ᶠ n in atTop, IntegrableProbe p (responseResidual Δ B z D p Y n) :=
  h.normalized.mono fun _ hn => hn.sub
    ((IntegrableProbe.of_admissible (admissible_template _ _ _ _ _)).smul _)

theorem residual_support (h : TrueResponse p Y) (Δ B : ℝ) (z : Spacing → Spacing)
    (D : Calibration) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      DependsOn (responseResidual Δ B z D p Y n) (box (⌊ρ * n⌋₊ - 1) : Set Site) := by
  have ht : Tendsto (fun n : ℕ => ⌊ρ * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  filter_upwards [h.support ρ hρ, ht.eventually_gt_atTop (D.base p).val] with n hn hbase
  have he := dependsOn_box_mono (show (D.base p).val ≤ ⌊ρ * n⌋₊ - 1 by omega)
    (template_dependsOn Δ B z (D.base p) (polarization p))
  intro σ τ hστ
  simp only [responseResidual, Pi.sub_apply, Pi.smul_apply, responseTemplate_dependsOn hn hστ,
    he hστ]

/-- Uniform boundedness of the projected response, when the original
response has bounded free prediction at its own length. -/
theorem bounded (h : TrueResponse p Y) (hcal : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : FiniteComparison ν Δ p ε C) (hm : MeterBound ν Δ p ε)
    (hp : PredictionComparison (Admissible p))
    (hy : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, prediction (Y n) n ≤ A) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, |responseCoefficient D p Y n * D.factor p n| ≤ A := by
  have hd := (integrable_estimates hcal hε hf hm hp).1
  obtain ⟨_, _, hcal⟩ := hcal
  exact hd.bounded (hcal p).1 h.normalized h.inside hy

/-- The block estimate with a summable error at powers of two. -/
theorem step (h : TrueResponse p Y) (hcal : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : FiniteComparison ν Δ p ε C) (hm : MeterBound ν Δ p ε)
    (hp : PredictionComparison (Admissible p)) :
    ∃ e : ℕ → ℝ,
      (∀ᶠ n in atTop, ∀ m, n ≤ m → m ≤ 2 * n →
        |responseCoefficient D p Y m - responseCoefficient D p Y n| * D.factor p n ≤ e n) ∧
      Summable (fun j : ℕ => e (2 ^ j)) := by
  have hd := (integrable_estimates hcal hε hf hm hp).1
  obtain ⟨_, _, hcal⟩ := hcal
  obtain ⟨hw, _, hs, _⟩ := hcal p
  have hnorm := h.normalized
  have hin := h.inside
  obtain ⟨g, _, _, _, _, hh, _, _, _, _, _, θ, K, hθ, hK, hstep⟩ := h
  obtain ⟨A, _, ha⟩ := hd.adjacent (e := fun n => g n ^ θ) hw hs hnorm hin ⟨K, hK, hstep⟩
  exact ⟨fun n => A * g n ^ θ, ha, (hh.summable_dyadic hθ).mul_left A⟩

end TrueResponse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
