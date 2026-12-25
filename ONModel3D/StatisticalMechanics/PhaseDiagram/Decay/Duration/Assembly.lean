module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Uniform

/-! Equations (1) and (2) of summable/duration.md at all large dyadic scales, from the
correlation inequalities and the moments of the double charge. The constants do not
depend on the scale, the inner shell, the outer window or the order of the moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory Filter
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j m : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The relative amplitude `c R = b R / (√2 g R)`. -/
def ratio (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  double i j ν R / (√2 * axial i j ν R)

/-- The rate `Λ` of a single end, averaged over the inner shell. -/
def rate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (k R : ℕ)
    (I : Finset Site) : ℝ :=
  (∑ x ∈ I, visit i j ν W k x) / (R : ℝ) ^ 2

/-- The admissible shells and outer windows at the scale `R`. -/
structure Admissible (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (α C : ℝ)
    (M k R : ℕ) (I : Finset Site) (W : Window) : Prop where
  shell : ∀ x ∈ I, α * (R : ℝ) ≤ ‖x‖ ∧ x ∈ box (M * R)
  nonneg : 0 ≤ W
  unit : two i j ν (unit 0) W = 1
  bound : ∀ x ∈ I, two i j ν (Duration.unit x) W ≤ C
  mass : 0 < arm i j ν W k
  lower : 0 < arm i j ν W (k - 1)

theorem Frame.mono {B : ℕ} {C C' K r b g : ℝ} {I V Q : Finset Site}
    (hf : Frame i j ν B C K r b g I V Q) (hC : C ≤ C') : Frame i j ν B C' K r b g I V Q :=
  { hf with
    cost := hf.cost.trans hC
    inner := fun y hy => (hf.inner y hy).trans hC }

variable {a D α : ℝ} {B : ℕ}

/-- Equation (1). -/
theorem duration_of (h : BoundaryState β ν) (hij : i ≠ j) (hq : Inequalities i j m ν)
    (ha : 0 < a) (hlim : Tendsto (fun R : ℕ => (R : ℝ) * axial i j ν R) atTop (𝓝 a))
    (hpow : ∀ᶠ n : ℕ in atTop, DoubleMoment i j ν D B (2 ^ n)) (hα : 0 < α) (C : ℝ) (M : ℕ)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ (C' : ℝ) (B' : ℕ), 0 < C' ∧ ∀ᶠ n : ℕ in atTop, ∀ (I : Finset Site) (W : Window),
      Admissible i j ν α C M k (2 ^ n) I W → ∀ l : ℕ, 1 ≤ l →
        ((∑ x ∈ I, stay i j m ν W k x) /
            (((2 ^ n : ℕ) : ℝ) ^ 3 * double i j ν (2 ^ n))) ^ (2 * l) ≤
          (C' * l ^ B') ^ (2 * l) * ((1 + rate i j ν W k (2 ^ n) I) *
            ((ratio i j ν (2 ^ n))⁻¹ ^ (2 * k) * (arm i j ν W (k - 1))⁻¹ ^ (k - 1))) := by
  obtain ⟨C₁, K, hC₁, hK, q, hf⟩ := exists_frame h hij hq.row ha hlim hpow hα M
  have hc := one_le_cost (k := k) (one_le_two.trans hk) (hC₁.trans (le_max_left C₁ C)) hK
  refine ⟨16 * cost k (max C₁ C) K * K ^ 2, 2 * k + (B + 1) + 1, by positivity, ?_⟩
  filter_upwards [hf] with n hn I W hW l hl
  exact time_moment hq h.stationary ((hn.2 I hW.shell).mono (le_max_left _ _)) hW.nonneg hW.unit
    (fun x hx => (hW.bound x hx).trans (le_max_right _ _)) hk hl hW.mass hW.lower

/-- Equation (2), from the lower bound of the time by the rate. -/
theorem rate_of (h : BoundaryState β ν) (hij : i ≠ j) (hq : Inequalities i j m ν)
    (ha : 0 < a) (hlim : Tendsto (fun R : ℕ => (R : ℝ) * axial i j ν R) atTop (𝓝 a))
    (hpow : ∀ᶠ n : ℕ in atTop, DoubleMoment i j ν D B (2 ^ n)) (hα : 0 < α) (C : ℝ) (M : ℕ)
    {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    ∃ (C' : ℝ) (B' : ℕ), 0 < C' ∧ ∀ᶠ n : ℕ in atTop, ∀ (I : Finset Site) (W : Window),
      Admissible i j ν α C M k (2 ^ n) I W →
        (∀ x ∈ I, c * ratio i j ν (2 ^ n) * visit i j ν W k x ≤ stay i j m ν W k x) →
          rate i j ν W k (2 ^ n) I ≤
            C' * (1 + Real.log (ratio i j ν (2 ^ n))⁻¹ + Real.log (arm i j ν W (k - 1))⁻¹) ^ B' := by
  obtain ⟨C₁, K, hC₁, hK, q, hf⟩ := exists_frame h hij hq.row ha hlim hpow hα M
  have hc' := one_le_cost (k := k) (one_le_two.trans hk) (hC₁.trans (le_max_left C₁ C)) hK
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨rateCost k (B + 1) (max C₁ C) K c, 2 * (2 * k + (B + 1) + 1),
    by unfold rateCost; positivity, ?_⟩
  filter_upwards [hf] with n hn I W hW hs
  exact rate_le hq h.stationary ((hn.2 I hW.shell).mono (le_max_left _ _)) hn.1 hW.nonneg hW.unit
    (fun x hx => (hW.bound x hx).trans (le_max_right _ _)) hk hW.mass hW.lower hc hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
