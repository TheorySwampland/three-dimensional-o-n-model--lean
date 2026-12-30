module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Wave
import Mathlib.Tactic.Linarith

/-! Bounded magnetic observations, with an explicit time interval
after displacement of either annular half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}
open Critical QFTInfra.Foundation
open Uniqueness (Realizes)
open Wall.Separation (Annulus Window)
open Stiffness.Markov (lower upper)
open Along (Phase Cost flight)
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {D : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {M : FieldLaw 2} (h : Realizes ν D p u M)
    (hD : IsRawField D) {t δ : ℝ} {g f : Annulus t} {j : ι → ℕ}

variable {s w : ℝ}

def slab (t : ℝ) (n : ℕ) : Set Site :=
  upper 2 (cut (4*t) n) ∩ lower 2 (cut (16*t) n)

def shifted (g : Annulus t) (s : ℝ) (i : ℕ) (σ : Ω) :=
  signal h g i (flight 2 (offset s (u i)) σ)

include hD in
theorem shifted_support (g : Annulus t) (s : ℝ) (i : ℕ) {A : Set Site}
    (ha : ∀ z : Site, |site (u i) z 2| ≤ 2*t →
      Pi.single 2 (2*offset s (u i)) + z ∈ A) :
    Phase A (shifted h g s i) := by
  have h₀ := support h hD g i {z | |site (u i) z 2| ≤ 2*t} (fun z hz =>
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ 2).trans (g.property _ hz).2))
  exact h₀.fly 2 (offset s (u i)) ha

include hD in
theorem inside (g : Annulus t) (ht : 0 < t) (hs : s ∈ Set.Ioo (9*t) (11*t)) :
    ∀ᶠ i in atTop, Phase (slab t (u i)) (shifted h g s i) := by
  have hl := level_limit h.strict.tendsto_atTop (show 0 < 4*t by positivity)
  have hr := level_limit h.strict.tendsto_atTop (show 0 < 16*t by positivity)
  have hu := offset_limit h.strict.tendsto_atTop s
  filter_upwards [hl.eventually_lt (hu.sub_const (2*t)) (by linarith only [ht, hs.1]),
    (hu.add_const (2*t)).eventually_lt hr (by linarith only [ht,hs.2]),
    spacing_pos h.strict.tendsto_atTop] with i hl hr hp
  refine shifted_support h hD g s i fun z hz => ?_
  rw [site,abs_le] at hz
  change cut (4*t) (u i) ≤ (Pi.single 2 (2*offset s (u i)) + z : Site) 2 ∧
    (Pi.single 2 (2*offset s (u i)) + z : Site) 2 ≤ cut (16*t) (u i)
  rw [Pi.add_apply,Pi.single_eq_same]
  have hv : ∀ a b : ℤ, spacing (u i)*a < spacing (u i)*b → a ≤ b := by
    intro a b he
    exact Int.cast_le.mp ((mul_lt_mul_iff_right₀ hp).mp he).le
  constructor <;> apply hv <;> push_cast <;> linarith only [hl,hr,hz.1,hz.2]

include hD in
theorem earlier (g : Annulus t) (ht : 0 < t) (hs : s < -(9*t)) :
    ∀ᶠ i in atTop, Phase (lower 2 (-1)) (shifted h g s i) := by
  have hu := offset_limit h.strict.tendsto_atTop s
  filter_upwards [hu.eventually_lt_const (show s < -(2*t) by linarith),
    spacing_pos h.strict.tendsto_atTop] with i hi hp
  refine shifted_support h hD g s i fun z hz => ?_
  rw [site,abs_le] at hz
  change (Pi.single 2 (2*offset s (u i)) + z : Site) 2 ≤ -1
  rw [Pi.add_apply,Pi.single_eq_same]
  have hneg : spacing (u i) * (((2*offset s (u i) + z 2 : ℤ)):ℝ) < 0 := by
    push_cast
    linarith only [hi,hz.2]
  have h₀ : 2*offset s (u i) + z 2 < 0 := by
    exact_mod_cast neg_of_mul_neg_right hneg hp.le
  omega

theorem product {A : Set Site} {X Y : Ω → ℂ} (hx : Phase A X) (hy : Phase A Y) :
    Phase A (fun σ => X σ * Y σ) :=
  ⟨hx.continuous.mul hy.continuous,fun σ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx.bound _)).trans (hy.bound _),
    fun _ _ he => congrArg₂ (· * ·) (hx.support he) (hy.support he)⟩

theorem amplitude (g f : Annulus t) (s w : ℝ) (i : ℕ) (σ : Ω) :
    ‖moved (u i) (signal h g i) (signal h f i) s w σ‖ = 1 := by
  rw [moved,norm_mul,norm_signal,norm_signal,one_mul]

include hD in
theorem moved_continuous (g f : Annulus t) (s w : ℝ) (i : ℕ) :
    Continuous (moved (u i) (signal h g i) (signal h f i) s w) :=
  ((continuous_signal h hD g i).comp (Along.continuous_flight _ _)).mul
    ((continuous_signal h hD f i).comp (Along.continuous_flight _ _))

theorem scaled_time {s : ℝ} (ht : 0 < t) (hs : s ∈ Set.Ioo (9:ℝ) 11) :
    t*s ∈ Set.Ioo (9*t) (11*t) :=
  ⟨by rw [mul_comm 9]; exact mul_lt_mul_of_pos_left hs.1 ht,
    by rw [mul_comm 11]; exact mul_lt_mul_of_pos_left hs.2 ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
