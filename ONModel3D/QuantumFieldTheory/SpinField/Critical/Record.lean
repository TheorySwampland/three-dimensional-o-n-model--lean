module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Susceptibility
public import NonzeroQFT.SelectionSlab
import NonzeroQFT.SelectionScale

/-! A common sequence of reciprocal meshes with a definite fraction
of susceptibility away from the diagonal. Use records of Xₙ²/n so that
linear lower growth suffices even when Xₙ/n stays bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (selectionSlab box_sub_half_sum_le_six_mul_selectionSlab_sum)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Coordinate interchanges with the time direction and coordinate
reflections suffice for the positive time slab estimate. -/
def HasCubicTwoPoint (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  (∀ x : Site, ∀ i : Fin 3,
    spinTwoPoint ν (fun j => x (Equiv.swap 0 i j)) = spinTwoPoint ν x) ∧
  ∀ x : Site, ∀ i : Fin 3, spinTwoPoint ν (Function.update x i (-x i)) = spinTwoPoint ν x

/-- Countably many record scales without assuming growth strictly faster
than linear. The numerical ratio 3/4 is a relaxation of 1/√2. -/
theorem exists_half_drop (χ : ℕ → ℝ) (hp : ∀ n, 0 < χ n)
    (hu : ∀ C : ℝ, ∃ n : ℕ, 0 < n ∧ C < (χ n)^2 / (n : ℝ)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ (∀ j, 0 < r j) ∧
      ∀ j, χ (r j / 2) ≤ (3/4) * χ (r j) := by
  obtain ⟨r,hr,hr2,_,hd⟩ := NonzeroQFT.exists_susceptibility_scale (fun n => (χ n)^2)
    (fun n => sq_pos_of_pos (hp n)) hu
  refine ⟨r,hr,fun j => Nat.zero_lt_of_lt (hr2 j), fun j => ?_⟩
  have hle := (div_le_iff₀ (sq_pos_of_pos (hp (r j)))).mp (hd j)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (hp _).le)
  nlinarith only [hle, sq_nonneg (χ (r j))]

theorem unbounded_sq_ratio {χ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hχ : ∀ n : ℕ, 0 < n → c * n ≤ χ n) (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ C < (χ n)^2 / (n : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C / c^2))
  have hn' := (le_max_left _ _).trans_lt hn
  have hn0 := Nat.cast_pos.mp hn'
  refine ⟨n, hn0, (lt_div_iff₀ hn').mpr ?_⟩
  have hlt := (div_lt_iff₀ (sq_pos_of_pos hc)).mp ((le_max_right _ _).trans_lt hn)
  calc
    C * n < (n * c^2) * n := mul_lt_mul_of_pos_right hlt hn'
    _ = (c * n)^2 := by ring
    _ ≤ (χ n)^2 := pow_le_pow_left₀ (mul_nonneg hc.le hn'.le) (hχ n hn0) _

/-- One slab works for all spin components, since the susceptibility
uses the dot-product correlation. -/
theorem slab_lower (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hc : HasCubicTwoPoint ν)
    {n : ℕ} (hd : susceptibility ν (n/2) ≤ (3/4) * susceptibility ν n) :
    susceptibility ν n / 24 ≤ ∑ x ∈ selectionSlab n, spinTwoPoint ν x := by
  have he := box_sub_half_sum_le_six_mul_selectionSlab_sum n _ hg hc.1 hc.2
  change susceptibility ν n - susceptibility ν (n/2) ≤ _ at he
  linarith only [hd, he]

/-- Reciprocal of a positive radius, with the positivity carried by the type. -/
def reciprocal (n : ℕ) (hn : 0 < n) : Spacing :=
  ⟨(n : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr hn)⟩

theorem vanishing_reciprocal {r : ℕ → ℕ} (hr : StrictMono r) (hp : ∀ j, 0 < r j) :
    Vanishing (fun j => reciprocal (r j) (hp j)) := by
  have ht : Tendsto (fun j => (r j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop
  exact tendsto_inv_atTop_zero.comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
