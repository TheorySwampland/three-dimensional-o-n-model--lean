module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Repeat
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Good
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Entry

/-! The distinguished entry in a moment is the defect of a smoothing operation. The
remaining entries are arbitrary bounded readings of their balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (avg)
open Cumulant.Model (IsKernel Param kernel)

variable {P : Param} {l : ℕ}

/-- Radius of the readings at level `l`, before applying the kernel. -/
def radius (P : Param) (l : ℕ) := 3 * P.d * P.M^l

/-- Upper bound on the mass of the defect. -/
def mass (K : ℕ) : ℝ := 1 + 8 * (K:ℝ)^3

/-- The gain without the mass factor. -/
def rate (P : Param) (l : ℕ) : ℝ :=
  (4 * Source.gain / (P.M^10 * P.ratio l ^ P.ε)) ^ P.K

/-- A choice of norm sufficient for the last, fully separated estimate. -/
def basic (P : Param) : Param := {P with Λ := 8 * (P.K:ℝ)^3}

theorem basic_fits (h : P.Fits) : (basic P).Fits := by
  have hK : (1:ℝ) ≤ P.K := by exact_mod_cast h.K
  have hn : (1:ℝ) ≤ 8 * (P.K:ℝ)^3 := by linarith [one_le_pow₀ hK (n := 3)]
  refine ⟨h.d,h.K,h.three,h.order,h.label,h.L,h.β,h.ρ,h.ε,hn,le_rfl,?_⟩
  have hg : 0 < Source.gain := by norm_num [Source.gain]
  have hm := h.M_pos
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl h.norm) (by positivity)).trans h.gain

theorem rate_nonneg (h : P.Fits) (l : ℕ) : 0 ≤ rate P l := by
  have hm := h.M_pos
  have hp := h.power l
  have hg : 0 < Source.gain := by norm_num [Source.gain]
  unfold rate
  positivity

/-- The factor at the target, as an entry in the product over the whole block. -/
def probe (i : ι) (θ : Site →₀ ℝ) (F : SpinConfiguration N → ℝ)
    (G : ι → SpinConfiguration N → ℝ) (j : ι) (σ : SpinConfiguration N) : ℝ :=
  if j = i then F σ - avg Cumulant.Model.move θ F σ else G j σ

def probeCap (i : ι) (K : ℕ) (A : ℝ) (B : ι → ℝ) (j : ι) : ℝ :=
  if j = i then mass K * A else B j

variable {θ : Site →₀ ℝ} {F : SpinConfiguration N → ℝ} {A : ℝ}

omit [DecidableEq ι] in
theorem sites_translate {y z : Site} (h : Measurable[sites (ball y r)] F) :
    Measurable[sites (ball (y + z) r)] fun σ => F (Cumulant.Model.move z σ) := by
  refine (Cumulant.Model.sites_move z h).mono (Cumulant.Model.sites_mono ?_) le_rfl
  intro u hu c
  have h₁ := hu c
  rw [Pi.sub_apply] at h₁
  rw [Pi.add_apply, ← sub_sub, sub_right_comm]
  exact h₁

theorem avg_translate (z : Site) (σ : SpinConfiguration N) :
    avg Cumulant.Model.move θ F (Cumulant.Model.move z σ) =
      avg Cumulant.Model.move θ (fun τ => F (Cumulant.Model.move z τ)) σ := by
  refine sum_congr rfl fun y _ => congrArg (θ y * ·) (congrArg F ?_)
  exact funext fun x => congrArg σ (add_right_comm x y z)

theorem probe_reads {s : ℕ} (hi : i ∉ D) (hθ : IsKernel K s θ)
    (hF : Measurable[sites (ball (x i) r)] F) (hA : ∀ σ, |F σ| ≤ A)
    (hX : Reads D x r X B) :
    Reads (insert i D) x (r+s) (probe i θ F X) (probeCap i K A B) := by
  have h₁ (j : ι) : sites (N := N) (ball (x j) r) ≤ sites (ball (x j) (r+s)) :=
    Cumulant.Model.sites_mono (Cumulant.ball_mono _ (by omega))
  constructor
  · intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · have ha : Measurable[sites (ball (x j) (r+s))] (avg Cumulant.Model.move θ F) := by
        refine Finset.measurable_sum _ fun z hz => Measurable.const_mul ?_ _
        exact (sites_translate (z := z) hF).mono (Cumulant.Model.sites_mono
          (Cumulant.ball_subset (s := s) (fun c => by simpa using hθ.support z hz c) le_rfl)) le_rfl
      unfold probe
      simp only [ite_true]
      exact (hF.mono (h₁ j) le_rfl).sub ha
    · have hji : j ≠ i := fun he => hi (he ▸ hj)
      unfold probe
      simpa only [ite_eq_right hji] using (hX.field j hj).mono (h₁ j) le_rfl
  · intro j hj σ
    rcases mem_insert.1 hj with rfl | hj
    · rw [probe, probeCap, ite_eq_left rfl, ite_eq_left rfl, mass, add_mul, one_mul]
      refine (abs_sub _ _).trans (add_le_add (hA σ) ?_)
      exact (Cumulant.abs_avg_le _ _ hA σ).trans
        (mul_le_mul_of_nonneg_right hθ.mass ((abs_nonneg _).trans (hA σ)))
    · have hji : j ≠ i := fun he => hi (he ▸ hj)
      rw [probe, probeCap, ite_eq_right hji, ite_eq_right hji]
      exact hX.bound j hj σ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
