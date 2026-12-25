module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Input

/-! The elementary facts on tables and on the axial profiles which are used in
twoplane/envelope.md, average.md and regular.md, and the smoothed amplitude `B`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)

variable {N : ℕ+}

structure Profile (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  nonneg : ∀ P M, 0 ≤ table i j ν P M
  flip : ∀ P M, table i j ν P M = table i j ν M P
  neutral : ∀ P M : Multiset Site, P.card ≠ M.card → table i j ν P M = 0
  empty : table i j ν 0 0 = 1
  shift : ∀ P M v, table i j ν (P.map (· + v)) (M.map (· + v)) = table i j ν P M
  one : ∀ x y, table i j ν {x} {y} = charge i j 1 ν (y - x)
  two : ∀ x y, table i j ν {x,x} {y,y} = charge i j 2 ν (y - x)
  even : ∀ k x, charge i j k ν (-x) = charge i j k ν x
  axis_le : ∀ x, charge i j 1 ν x ≤ axial i j ν (radius x)
  anti : Antitone (axial i j ν)
  pos : ∀ r, 0 < axial i j ν r
  le_one : ∀ r, axial i j ν r ≤ 1
  double_anti : Antitone (double i j ν)
  double_pos : ∀ r, 0 < double i j ν r
  convex : ∀ r d, axial i j ν (r + d) ^ 2 ≤ axial i j ν r * axial i j ν (r + 2 * d)
  double_convex : ∀ r d, double i j ν (r + d) ^ 2 ≤ double i j ν r * double i j ν (r + 2 * d)
  near : ∀ c : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℕ) (w : Site), 1 ≤ r →
    axial i j ν (r / 256) ≤ c * axial i j ν r → (radius w : ℝ) ≤ ε * r →
      axial i j ν r / 2 ≤ charge i j 1 ν (axis r + w)
  double_near : ∀ c : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℕ) (w : Site), 1 ≤ r →
    double i j ν (r / 256) ^ 2 ≤ c * double i j ν r ^ 2 → (radius w : ℝ) ≤ ε * r →
      double i j ν r ^ 2 / 2 ≤ charge i j 2 ν (axis r + w)

variable {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {ρ C M : ℝ} {l r d : ℕ}

theorem le_envelope (hl : 1 ≤ l) (hr : l ≤ r) :
    ((l:ℝ) / r) ^ ρ * double i j ν l ≤ envelope i j ν ρ r :=
  le_ciSup (f := fun l : Finset.Icc 1 r => ((l.val:ℝ) / r) ^ ρ * double i j ν l.val)
    (Set.finite_range _).bddAbove ⟨l,Finset.mem_Icc.mpr ⟨hl,hr⟩⟩

theorem envelope_le (hr : 1 ≤ r)
    (h : ∀ l, 1 ≤ l → l ≤ r → ((l:ℝ) / r) ^ ρ * double i j ν l ≤ M) :
    envelope i j ν ρ r ≤ M := by
  have : Nonempty (Finset.Icc 1 r) := ⟨⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hr⟩⟩⟩
  exact ciSup_le fun l => h _ (Finset.mem_Icc.mp l.property).1 (Finset.mem_Icc.mp l.property).2

theorem double_le_envelope (hr : 1 ≤ r) : double i j ν r ≤ envelope i j ν ρ r := by
  have h := le_envelope (i := i) (j := j) (ν := ν) (ρ := ρ) hr le_rfl
  rwa [div_self (by positivity),Real.one_rpow,one_mul] at h

theorem double_le_scale (hl : 1 ≤ l) (hr : l ≤ r) :
    double i j ν l ≤ ((r:ℝ) / l) ^ ρ * envelope i j ν ρ r := by
  have h := le_envelope (i := i) (j := j) (ν := ν) (ρ := ρ) hl hr
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hr' : (0:ℝ) < r := by exact_mod_cast hl.trans hr
  have hp : (0:ℝ) < ((l:ℝ) / r) ^ ρ := by positivity
  rw [← inv_div,Real.inv_rpow (by positivity),inv_mul_eq_div,le_div_iff₀' hp]
  exact h

theorem envelope_scale (hr : 1 ≤ r) (hd : r ≤ d) :
    envelope i j ν ρ r ≤ ((d:ℝ) / r) ^ ρ * envelope i j ν ρ d := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hd' : (0:ℝ) < d := by exact_mod_cast hr.trans hd
  refine envelope_le hr fun l hl hu => ?_
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  refine (mul_le_mul_of_nonneg_left (double_le_scale (ρ := ρ) hl (hu.trans hd))
    (by positivity)).trans_eq ?_
  rw [← mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

theorem record_iff (hr : 1 ≤ r) :
    IsRecord (double i j ν) ρ C r ↔ envelope i j ν ρ r ≤ C * double i j ν r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  constructor
  · refine fun h => envelope_le hr fun l hl hu => ?_
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    refine (mul_le_mul_of_nonneg_left (h l hl hu) (by positivity)).trans_eq ?_
    have he : ((l:ℝ) / r) ^ ρ * ((r:ℝ) / l) ^ ρ = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),div_mul_div_cancel₀ hr'.ne',
        div_self hl'.ne',Real.one_rpow]
    linear_combination C * double i j ν r * he
  · intro h l hl hu
    refine (double_le_scale (ρ := ρ) hl hu).trans ((mul_le_mul_of_nonneg_left h
      (by positivity)).trans_eq (by ring))

namespace Profile

variable (p : Profile i j ν)
include p

theorem envelope_pos (hr : 1 ≤ r) : 0 < envelope i j ν ρ r :=
  (p.double_pos r).trans_le (double_le_envelope hr)

/-- The smoothed amplitude decreases. -/
theorem envelope_anti (hρ : 0 ≤ ρ) (hr : 1 ≤ r) (hd : r ≤ d) :
    envelope i j ν ρ d ≤ envelope i j ν ρ r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hd' : (r:ℝ) ≤ d := by exact_mod_cast hd
  refine envelope_le (hr.trans hd) fun l hl hu => ?_
  rcases le_total l r with h | h
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (p.double_pos l).le) (le_envelope hl h)
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hr' hd') hρ
  · refine le_trans ?_ ((p.double_anti h).trans (double_le_envelope hr))
    refine mul_le_of_le_one_left (p.double_pos l).le (Real.rpow_le_one (by positivity) ?_ hρ)
    exact div_le_one_of_le₀ (by exact_mod_cast hu) (by positivity)

omit p in
/-- The lower bound given by the first bond. -/
theorem envelope_floor (hr : 1 ≤ r) :
    double i j ν 1 ≤ (r:ℝ) ^ ρ * envelope i j ν ρ r := by
  simpa using double_le_scale (i := i) (j := j) (ν := ν) (ρ := ρ) le_rfl hr

end Profile

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
