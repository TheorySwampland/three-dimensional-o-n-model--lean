module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Report.Many
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Current.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Observe
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Total
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Answer

/-! The concrete face-by-face protocol, with its raw gain, additional
signal and zero-field kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report Filter
open Schatten (norm)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
  (rate rate_le raw_eq scaled_le)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ} {τ a : ℝ}
  {P : Protocol ↥(slab s w R) K} {g : ℕ → Record K → SpinConfiguration N → ℝ}

/-- Fixed observation data, common to all the tests and all choices of
the eventual stopping rule. -/
structure Observation (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Protocol ↥(slab s w R) K) (g : ℕ → Record K → SpinConfiguration N → ℝ)
    (m : ℕ) (τ : ℝ) where
  dimension : 2 ≤ N.val
  distinct : i ≠ j
  strength : 1 ≤ unit i j ν R
  nonneg : 0 ≤ τ
  small : τ ≤ 1
  step : ↥(slab s w R) × Fin m ≃ Fin K
  γ : ℝ
  c₁ : ℝ
  C₁ : ℝ
  faces : Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c₁ C₁
  ι : Type
  pass : ι → Record K → SpinConfiguration N → ℝ
  keep : Keeping P (signal i j _) pass g
  reg : Regular (signal i j (slab s w R)) ν.toMeasure

namespace Observation

variable (O : Observation i j ν P g m τ)

abbrev walk := O.keep.walk O.reg

/-- The deterministic choice of the starting time on each face. -/
def start := O.faces.ordered.exists_start.choose

include O in
theorem pos : 0 < unit i j ν R := zero_lt_one.trans_le O.strength

def plan : Plan O.walk P.site m τ where
  Q := scaled i j ν R (slab s w R)
  tame := tame_scaled O.dimension O.distinct R _
  γ := rate P (unit i j ν R)
  v := P.keepDrift (signal i j _) (g K)
  shift := tame_shift O.keep O.reg
  signal k ξ ω := by
    rw [← raw_eq O.keep O.reg O.pos]
    exact P.keptSignal_eq _ _ k ξ ω
  known k ξ η h := by simp only [rate,P.adapted k ξ η h]
  gain := rate_le O.faces O.pos
  nonneg := O.nonneg
  small := O.small
  step := O.step
  start := O.start
  many := O.faces.positive
  label := O.faces.site
  count x := (count_faces O.faces.site x).le
  ordered := O.faces.ordered
  sweep := O.faces.ordered.exists_start.choose_spec.1
  short := O.faces.ordered.exists_start.choose_spec.2.1
  monotone := O.faces.ordered.exists_start.choose_spec.2.2.1
  before := O.faces.ordered.exists_start.choose_spec.2.2.2
  Z₂ := pair i j ν R s w
  Z₃ := triple i j ν R s w
  symmetric := pair_symm
  swap := triple_swap
  last := triple_last

include O in
theorem gain (k : Fin K) (ξ : Record K) : P.gain k ξ ≤ √(1 / m) := by
  refine Real.le_sqrt_of_sq_le ((O.faces.gain k ξ).trans ?_)
  have hy := O.strength
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr O.faces.positive
  exact div_le_div₀ zero_le_one O.small hm (le_mul_of_one_le_left hm.le hy)

theorem push {z : ℝ} {act : ℕ → Record K → Prop}
    (u : Guard P (signal i j _) ν.toMeasure (g K) z act) (hz : z ≤ 1) (ξ : Record K) :
    ∑ k, Low.upTo ((u.system O.keep O.reg).time ξ) k (O.walk.push k ξ) ^ 2 ≤
      2 * ((Fintype.card ↥(slab s w R):ℝ) + 2) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr O.faces.positive
  have hK : (K:ℝ) = Fintype.card ↥(slab s w R) * (m:ℝ) := by
    exact_mod_cast Slice.card_protocol O.step
  refine (push_bound O.keep O.reg (u.system O.keep O.reg) u.pos.le (u.budget O.keep O.reg ξ)
    (fun k => O.gain k ξ)).trans ?_
  rw [Real.sq_sqrt (by positivity),hK,mul_assoc,mul_div_cancel₀ _ hm.ne',mul_one]
  linarith

end Observation

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
