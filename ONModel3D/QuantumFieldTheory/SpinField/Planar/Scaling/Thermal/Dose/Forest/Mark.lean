module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Table
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Exact compactly supported insertions for the two critical sources.
Their positions use the same counting measure as the marked forests.
The constant source uses a normalized dummy pair on the same support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open Critical MeasureTheory NonGaussian
open NonGaussian.Threshold (boxDensity)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R : ℕ}

/-- Centered thermal insertion in a single lattice direction. -/
def thermal (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R : ℕ) (e : LatticeBond) (σ : SpinConfiguration 2) : ℝ :=
  if e ∈ incidentBonds (box (M*R)) then
    (R : ℝ)^3 * ((readings ν (bondValue 2 e) - bondValue 2 e σ) / T R)
  else 0

theorem continuous_thermal (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R : ℕ) (e : LatticeBond) : Continuous (thermal ν T M R e) := by
  unfold thermal
  split
  · exact continuous_const.mul ((continuous_const.sub (bondValue 2 e).continuous).div_const _)
  · exact continuous_const

theorem sum_thermal (hR : 0 < R) (σ : SpinConfiguration 2) :
    (∑ e ∈ domain M R, thermal ν T M R e σ) / (R : ℝ)^3 = score ν T M R σ := by
  have hs : incidentBonds (box (M*R)) ⊆ domain M R := by
    refine (Pressure.incident_subset _).trans fun e he =>
      Finset.mem_product.mpr ⟨Cut.box_subset ?_ (Finset.mem_product.mp he).1, Finset.mem_univ _⟩
    rw [Nat.succ_mul]
    omega
  have h : (R : ℝ)^3 ≠ 0 := by positivity
  rw [← Finset.sum_subset hs (fun e _ he => by simp [thermal,he]), score]
  simp only [thermal, Finset.sum_ite_of_true (fun _ he => he), ← Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib, Pressure.readings_energy, Pressure.energy_apply]
  rw [mul_div_cancel_left₀ _ h]

/-- One direction represents each site. -/
def sites (R : ℕ) : Finset LatticeBond := box R ×ˢ {0}

def magnetic (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (flag : Bool) (x : Fin 2 → LatticeBond) (σ : SpinConfiguration 2) : ℝ :=
  if x 0 ∈ sites R then if x 1 ∈ sites R then
    if flag then ⟪(σ (x 0).1).val, (σ (x 1).1).val⟫_ℝ / boxDensity ν R
    else ((R : ℝ)^3 / (box R).card)^2
  else 0 else 0

theorem continuous_magnetic (ν : ProbabilityMeasure (SpinConfiguration 2))
    (R : ℕ) (flag : Bool) (x : Fin 2 → LatticeBond) :
    Continuous (magnetic ν R flag x) := by
  unfold magnetic
  split_ifs <;> first | exact continuous_const |
    exact ((continuous_spin 2 _).inner (continuous_spin 2 _)).div_const _

private theorem restrict_sites (M R : ℕ) (F : Site → Site → ℝ) :
    (∑ x ∈ domain M R, ∑ y ∈ domain M R, if x ∈ sites R then
      if y ∈ sites R then F x.1 y.1 else 0 else 0) =
        ∑ x ∈ box R, ∑ y ∈ box R, F x y := by
  have hs : sites R ⊆ domain M R := fun _ he =>
    Finset.mem_product.mpr ⟨Cut.box_subset (Nat.le_mul_of_pos_left _ (Nat.succ_pos M))
      (Finset.mem_product.mp he).1, Finset.mem_univ _⟩
  rw [← Finset.sum_subset hs (fun x _ hx => by simp [hx])]
  have H : (∑ x ∈ sites R, ∑ y ∈ sites R, F x.1 y.1) =
      ∑ x ∈ box R, ∑ y ∈ box R, F x y := by simp [sites]
  refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) H
  rw [← Finset.sum_subset hs (fun y _ hy => by simp [hy])]
  exact Finset.sum_congr rfl fun y hy => by simp [hx,hy]

theorem sum_magnetic (M : ℕ) (hR : 0 < R) (flag : Bool) (σ : SpinConfiguration 2) :
    mass M R (fun x => magnetic ν R flag x σ) =
      (if flag then window ν R else 1) σ := by
  let F := fun x y : Site => if flag then ⟪(σ x).val, (σ y).val⟫_ℝ / boxDensity ν R
      else ((R : ℝ)^3 / (box R).card)^2
  refine (mass_pair M R (fun x y => if x ∈ sites R then
    if y ∈ sites R then F x.1 y.1 else 0 else 0)).trans ?_
  rw [restrict_sites M R F]
  have h : (R : ℝ) ≠ 0 := by positivity
  cases flag
  · have hc : ((box R).card : ℝ) ≠ 0 := by rw [Pressure.box_card]; positivity
    simp only [F, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, Finset.sum_const,
      nsmul_eq_mul]
    field_simp
  · simp only [F, ↓reduceIte, ← Finset.sum_div, window, boxDensity]
    rw [div_div_eq_mul_div]
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
