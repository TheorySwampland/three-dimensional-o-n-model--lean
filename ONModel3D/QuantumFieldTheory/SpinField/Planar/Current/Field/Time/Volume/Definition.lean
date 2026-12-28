module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis

/-! Remaining time on the ordinary bridge after a stopping rule.
The prefix law has not yet been charged for its continuation.
All decisions may depend on the prefix and extra randomness.
Only tests on the terminal radii are needed for domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Bridge.Chain (see)
open Twist.Row
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open scoped ENNReal

variable {I E Ω : Type} [Fintype I] [Fintype E] [DecidableEq I] [MeasurableSpace Ω]

structure Dominated (G : Bridge.Graph I E) (q : I → ℝ) (y : I)
    (μ : Measure Ω) (a : Ω → I) (p : Ω → I → ℝ) : Prop where
  vertex : ∀ i, MeasurableSet {ω | a ω = i}
  radii : Measurable p
  inside : ∀ᵐ ω ∂μ, 0 ≤ p ω ∧ p ω ≤ q
  bound : ∀ b : I, ∀ F : (I → ℝ) → ℝ, Continuous F →
    (∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) →
    (∫⁻ ω, ENNReal.ofReal (see G (p ω) (a ω) b F) ∂μ) ≤ ENNReal.ofReal (see G q y b F)

def unit (t : ℕ) : ℝ :=
  (t:ℝ)^3 * Qualification.amplitude (XY.freeState betaChi) t

def future (G : Bridge.Graph I E) (D : Finset Site) (P : Site → I)
    (a : I) (p : I → ℝ) (d : Site → ℝ) :=
  ∑ j ∈ D, ∑ i ∈ D, d i * see G p a (P j) (fun r => p (P i) - r (P i))

def total (G : Bridge.Graph I E) (D : Finset Site) (P : Site → I)
    (y : I) (q : I → ℝ) (A : Finset Site) :=
  ∑ j ∈ D, see G q y (P j) (Label.clock q A P)

def power : ℝ := 6/7 + 1/70

/-- The same constant works for a fixed exceptional set and for
a weighted set selected at an arrival. The entrance measure and
all the displayed times are unnormalized. -/
structure Estimate (C U : ℝ) (B s t : ℕ) {P : Side} (o : Cube P)
    (q : Cube P → ℝ) (y : Cube P) : Prop where
  small : ∀ A ⊆ box (3*s), (A.card:ℝ) ≤ (s:ℝ)^3 * U / ((s:ℝ)/t)^B →
    total (Region.graph P) (box (3*s)) (Region.place o) y q A ≤
      C * unit t * ((box (3*s)).card * Jump.mean (Region.graph P) q (Region.place o) (box (3*s)) y)
  after : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      (a : Ω → Cube P) (p : Ω → Cube P → ℝ) (d : Ω → Site → ℝ),
    Dominated (Region.graph P) q y μ a p →
    (∀ᵐ ω ∂μ, (∀ i ∈ box (3*s), 0 ≤ d ω i ∧ d ω i ≤ U) ∧
      ∑ i ∈ box (3*s), d ω i ≤ U * ((s:ℝ)/t) * (t:ℝ)^3) →
    (∫⁻ ω, ENNReal.ofReal (future (Region.graph P) (box (3*s)) (Region.place o)
      (a ω) (p ω) (d ω)) ∂μ) ≤ ENNReal.ofReal
        (C * ((s:ℝ)/t)^power * unit t *
          ((box (3*s)).card * Jump.mean (Region.graph P) q (Region.place o) (box (3*s)) y))

variable {G : Bridge.Graph I E} {q : I → ℝ} {y : I} {μ : Measure Ω}
    {a : Ω → I} {p : Ω → I → ℝ}

theorem initial (G : Bridge.Graph I E) (hq : 0 ≤ q) (y : I) :
    Dominated G q y (Measure.dirac ()) (fun _ => y) (fun _ => q) := by
  refine ⟨fun i => ?_,measurable_const,Filter.Eventually.of_forall fun _ => ⟨hq,le_rfl⟩,?_⟩
  · by_cases h : y = i <;> simp [h]
  · intro b F _ _
    simp

theorem Dominated.mass (h : Dominated G q y μ a p) (hq : 0 ≤ q) (b : I) :
    (∫⁻ ω, ENNReal.ofReal (Bridge.response G (p ω) (a ω) b) ∂μ) ≤
      ENNReal.ofReal (Bridge.response G q y b) := by
  have hu := h.bound b (fun _ => 1) continuous_const (fun _ _ _ => zero_le_one)
  rw [Bridge.Chain.see_const G hq,mul_one] at hu
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hu
  filter_upwards [h.inside] with ω hω
  rw [Bridge.Chain.see_const G hω.1,mul_one]

theorem future_set (G : Bridge.Graph I E) (P : Site → I) (y : I)
    (hq : 0 ≤ q) {A D : Finset Site} (ha : A ⊆ D) :
    future G D P y q (fun i => if i ∈ A then 1 else 0) = total G D P y q A := by
  unfold future total Label.clock
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Bridge.Chain.see_sum G hq y (P j) A (f := fun i r => q (P i) - r (P i))
    (fun _ => continuous_const.sub (continuous_apply _))]
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ha]

theorem future_eq (G : Bridge.Graph I E) (D : Finset Site) (P : Site → I) (y : I)
    (hq : 0 ≤ q) (d : Site → ℝ) :
    future G D P y q d = ∑ j ∈ D, see G q y (P j)
      (fun r => ∑ i ∈ D, d i * (q (P i) - r (P i))) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Bridge.Chain.see_sum G hq y (P j) D (f := fun i r => d i * (q (P i) - r (P i)))
    (fun _ => continuous_const.mul (continuous_const.sub (continuous_apply _)))]
  exact Finset.sum_congr rfl fun i _ => (Bridge.Chain.see_mul G _ _ _ _ _).symm

theorem unit_pos {t : ℕ} (ht : 1 ≤ t) : 0 < unit t :=
  mul_pos (pow_pos (Nat.cast_pos.mpr ht) _) (Qualification.amplitude_pos Threshold.free_at_chi t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
