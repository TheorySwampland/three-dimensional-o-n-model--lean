module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Face
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Window

/-! The probability on translations of plateau/spread.md (2) as a window. Its coordinate along
the normal is uniform and points to the plane, and its transverse coordinates have geometric
weights. All its values are at most `4 / m ^ 3`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open Finset
open Duration (Window)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {k : Fin 3} {up : Bool} {m r : ℕ}

/-- The translation with given steps along the normal and in the two other directions. -/
def place (k : Fin 3) (up : Bool) (r : ℕ) (p : ℕ × ℕ × ℕ) : Site :=
  p.1 • (face k up).v + p.2.1 • Pi.single (k + 1) 1 + p.2.2 • Pi.single (k + 2) 1 +
    -(r • (face k up).v)

/-- The weight of that translation. -/
def weight (m : ℕ) (p : ℕ × ℕ × ℕ) : ℝ :=
  (m:ℝ)⁻¹ * ((mass m)⁻¹ * ratio m ^ p.2.1) * ((mass m)⁻¹ * ratio m ^ p.2.2)

/-- The steps of the three means. -/
def cells (m : ℕ) : Finset (ℕ × ℕ × ℕ) := range m ×ˢ range m ×ˢ range m

/-- The probability on translations. -/
def mean (k : Fin 3) (up : Bool) (m r : ℕ) : Window :=
  ∑ p ∈ cells m, Finsupp.single (place k up r p) (weight m p)

theorem place_eq (k : Fin 3) (up : Bool) (r : ℕ) (p : ℕ × ℕ × ℕ) :
    place k up r p k = (if up then (p.1:ℤ) - r else r - p.1) ∧
      place k up r p (k + 1) = p.2.1 ∧ place k up r p (k + 2) = p.2.2 := by
  have h1 : k + 1 ≠ k := by fin_cases k <;> decide
  have h2 : k + 2 ≠ k := by fin_cases k <;> decide
  have h3 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  cases up <;> simp [place, face_v, h1, h2, h3, h1.symm, h2.symm, h3.symm] <;> ring

theorem direction_cases (k l : Fin 3) : l = k ∨ l = k + 1 ∨ l = k + 2 := by
  fin_cases k <;> fin_cases l <;> decide

theorem place_injective (k : Fin 3) (up : Bool) (r : ℕ) : Function.Injective (place k up r) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  obtain ⟨h1, h2, h3⟩ := place_eq k up r (a, b, c)
  obtain ⟨h4, h5, h6⟩ := place_eq k up r (a', b', c')
  rw [← h] at h4 h5 h6
  rw [h1] at h4
  rw [h2] at h5
  rw [h3] at h6
  simp only [Prod.mk.injEq]
  cases up <;> simp at h4 h5 h6 <;> omega

theorem mean_element (k : Fin 3) (up : Bool) (m r : ℕ) :
    (AddMonoidAlgebra.ofCoeff (mean k up m r) : Shifts) =
      even m (face k up).v * fade m (Pi.single (k + 1) 1) * fade m (Pi.single (k + 2) 1) *
        tau (-(r • (face k up).v)) := by
  have h1 : (AddMonoidAlgebra.ofCoeff (mean k up m r) : Shifts) =
      ∑ p ∈ cells m, weight m p • tau (place k up r p) := by
    have h2 (p : ℕ × ℕ × ℕ) : weight m p • tau (place k up r p) =
        (AddMonoidAlgebra.ofCoeff (Finsupp.single (place k up r p) (weight m p)) : Shifts) := by
      rw [AddMonoidAlgebra.ofCoeff_single, tau, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp only [h2, mean]
    exact map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℝ) (M := Site)).symm _ _
  have key (f g h : ℕ → Shifts) (T : Shifts) :
      (∑ a ∈ range m, f a) * (∑ b ∈ range m, g b) * (∑ c ∈ range m, h c) * T =
        ∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m, f a * g b * h c * T := by
    rw [sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, sum_mul]
  rw [h1, cells, sum_product]
  simp only [sum_product, even, fade, smul_sum, smul_smul]
  rw [key]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [place, tau_add, tau_add, tau_add, tau_nsmul, tau_nsmul, tau_nsmul, weight]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

theorem weight_nonneg (hm : 1 ≤ m) (p : ℕ × ℕ × ℕ) : 0 ≤ weight m p := by
  have hq := ratio_nonneg hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hM : 0 < mass m := (half_pos hm0).trans_le (le_mass hm)
  unfold weight
  positivity

theorem weight_le (hm : 1 ≤ m) (p : ℕ × ℕ × ℕ) : weight m p ≤ 4 / (m:ℝ) ^ 3 := by
  have hq := ratio_nonneg hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hM : 0 < mass m := (half_pos hm0).trans_le (le_mass hm)
  have h1 (j : ℕ) : (mass m)⁻¹ * ratio m ^ j ≤ 2 / m := by
    calc _ ≤ ((m:ℝ) / 2)⁻¹ * 1 := mul_le_mul (inv_anti₀ (half_pos hm0) (le_mass hm))
          (pow_le_one₀ hq ratio_le) (by positivity) (by positivity)
      _ = 2 / m := by rw [mul_one, inv_div]
  calc weight m p ≤ (m:ℝ)⁻¹ * (2 / m) * (2 / m) := by
        unfold weight
        gcongr
        · exact h1 _
        · exact h1 _
    _ = _ := by
      field_simp
      norm_num

theorem weight_sum (hm : 1 ≤ m) : ∑ p ∈ cells m, weight m p = 1 := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hM : 0 < mass m := (half_pos hm0).trans_le (le_mass hm)
  have h1 : ∑ j ∈ range m, (mass m)⁻¹ * ratio m ^ j = 1 := by
    rw [← mul_sum]
    exact inv_mul_cancel₀ hM.ne'
  simp only [cells, sum_product, weight, ← mul_sum, h1, mul_one]
  simp [hm0.ne']

theorem mean_apply (k : Fin 3) (up : Bool) (m r : ℕ) (x : Site) :
    mean k up m r x = ∑ p ∈ (cells m).filter fun p => place k up r p = x, weight m p := by
  classical
  rw [mean, Finsupp.finsetSum_apply, sum_filter]
  exact sum_congr rfl fun p _ => Finsupp.single_apply

theorem mean_le (hm : 1 ≤ m) (x : Site) : mean k up m r x ≤ 4 / (m:ℝ) ^ 3 := by
  rw [mean_apply]
  refine (sum_le_card_nsmul _ _ _ fun p _ => weight_le hm p).trans ?_
  have h1 : ((cells m).filter fun p => place k up r p = x).card ≤ 1 :=
    card_le_one.mpr fun p hp q hq => place_injective k up r
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  rw [nsmul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast h1)

theorem mean_source (hm : 1 ≤ m) (hr : m ≤ r) : IsSource (mean k up m r) r where
  nonneg x := by
    rw [mean_apply]
    exact sum_nonneg fun p _ => weight_nonneg hm p
  total := by
    rw [mean, ← Finsupp.sum_finsetSum_index (by simp) (by simp)]
    simp only [Finsupp.sum_single_index]
    exact weight_sum hm
  support := by
    intro x hx
    rw [Finsupp.mem_support_iff, mean_apply] at hx
    obtain ⟨⟨a, b, c⟩, hp, -⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hp, rfl⟩ := mem_filter.mp hp
    have hp' : a < m ∧ b < m ∧ c < m := by simpa [cells] using hp
    obtain ⟨h1, h2, h3⟩ := place_eq k up r (a, b, c)
    dsimp only at h1 h2 h3
    refine mem_box.mpr fun l => ?_
    rcases direction_cases k l with rfl | rfl | rfl
    · rw [h1]
      cases up <;> simp <;> omega
    · rw [h2]
      omega
    · rw [h3]
      omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
