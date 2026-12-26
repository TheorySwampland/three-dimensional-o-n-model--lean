module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Mix
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Mark

/-! The cost of a family with a common moment order and summable width factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open Report Finset


variable {K R : ℕ} {ι : Type} {q δ : ℝ} {d : ℕ}

def sheet (hq : 0 < q) (hd : d ≠ 0) (v u : ι → ℝ) (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (X : ι → Record K → ℝ) (hX : ∀ i ξ, 0 ≤ X i ξ) : Threshold ι K where
  X := X
  order := fun _ => q
  degree := fun _ => d
  level := v
  scale := fun i => v i * u i
  nonneg := hX
  positive := fun _ => hq
  degree_ne := fun _ => hd
  scale_pos := fun i => mul_pos (hv i) (hu i)
  level_pos := hv

theorem cost_sheet [Fintype ι] (hq : 0 < q) (hd : d ≠ 0) (v u : ι → ℝ)
    (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i) (X : ι → Record K → ℝ) (hX : ∀ i ξ, 0 ≤ X i ξ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (sheet hq hd v u hv hu X hX).cost ε = ε^q * ∑ i, u i ^ q := by
  rw [Threshold.cost,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (ε * (v i * u i) / v i)^q = ε^q * u i^q
  rw [mul_comm (v i),← mul_assoc,mul_div_cancel_right₀ _ (hv i).ne',
    Real.mul_rpow hε (hu i).le]

/-- Price of a weak label. -/
def width (δ : ℝ) (I : Mark R) : ℝ := I.size^(δ/2)

/-- Price for the level ratio of each two-label threshold. -/
def area (δ : ℝ) (a : Mark R × Mark R) : ℝ := width δ a.1 * width δ a.2

theorem width_pos (δ : ℝ) (I : Mark R) : 0 < width δ I := Real.rpow_pos_of_pos I.size_pos _

theorem area_pos (δ : ℝ) (a : Mark R × Mark R) : 0 < area δ a :=
  mul_pos (width_pos δ _) (width_pos δ _)

theorem width_mul (δ : ℝ) (I : Mark R) : width δ I * width δ I = I.size ^ δ := by
  rw [width,← Real.rpow_add I.size_pos,add_halves]

theorem sum_width (R : ℕ) (h : 4 ≤ δ * q) : ∑ I : Mark R, (width δ I)^q ≤ 3 := by
  simp only [width,← Real.rpow_mul (Mark.size_pos _).le]
  exact Mark.sum_size R (by linarith)

theorem sum_area (R : ℕ) (h : 4 ≤ δ * q) : ∑ a : Mark R × Mark R, (area δ a)^q ≤ 9 := by
  rw [Fintype.sum_prod_type]
  simp only [area,Real.mul_rpow (width_pos _ _).le (width_pos _ _).le,← mul_sum,← sum_mul]
  have h₀ : 0 ≤ ∑ I : Mark R, (width δ I)^q :=
    sum_nonneg fun _ _ => Real.rpow_nonneg (width_pos _ _).le _
  exact (mul_le_mul (sum_width R h) (sum_width R h) h₀ (by norm_num)).trans (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
