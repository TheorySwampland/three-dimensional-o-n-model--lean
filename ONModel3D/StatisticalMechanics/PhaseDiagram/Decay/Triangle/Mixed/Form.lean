module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Tile
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Cost

/-! The deficit form of plateau/spread.md, (1), after the mean over translations: it is a
double sum over the tiles, each term is a form of four bounded windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Duration (Window)
open Fourth (form form_add form_smul form_swap form_swap_right form_pair reflect reflect_apply)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric spinSymmetric_of_isotropic)
open MeasureTheory
open Ratio.Trace (slide slide_apply mem_box)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {w P f : Window} {l r a : ℕ} {m t : ℤ} {x y : Site} {e : ℝ}

theorem form_add_two (hs : IsSpinSymmetric ν) (f g g' h k : Window) :
    form i j ν f (g + g') h k = form i j ν f g h k + form i j ν f g' h k := by
  rw [form_swap hs, form_add, form_swap hs g, form_swap hs g']

theorem form_smul_two (hs : IsSpinSymmetric ν) (c : ℝ) (f g h k : Window) :
    form i j ν f (c • g) h k = c * form i j ν f g h k := by
  rw [form_swap hs, form_smul, form_swap hs g]

/-- The form in its first pair. -/
def formLeft (i j : Fin N) (hs : IsSpinSymmetric ν) (h k : Window) :
    Window →ₗ[ℝ] Window →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => form i j ν f g h k) (fun f f' g => form_add f f' g h k)
    (fun c f g => form_smul c f g h k) (fun f g g' => form_add_two hs f g g' h k)
    fun c f g => form_smul_two hs c f g h k

/-- The form in its second pair, seen in a mirror. -/
def formRight (i j : Fin N) (hs : IsSpinSymmetric ν) (n : Normal) (m : ℤ) (f g : Window) :
    Window →ₗ[ℝ] Window →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun h k => form i j ν f g (reflect n m h) (reflect n m k))
    (fun h h' k => by
      simp only [reflect, Finsupp.mapDomain_add]
      rw [form_pair hs, form_add, form_pair hs f g, form_pair hs f g])
    (fun c h k => by
      simp only [reflect, Finsupp.mapDomain_smul]
      rw [form_pair hs, form_smul, form_pair hs f g, smul_eq_mul])
    (fun h k k' => by
      simp only [reflect, Finsupp.mapDomain_add]
      rw [form_pair hs, form_add_two hs, form_pair hs f g, form_pair hs f g])
    fun c h k => by
      simp only [reflect, Finsupp.mapDomain_smul]
      rw [form_pair hs, form_smul_two hs, form_pair hs f g, smul_eq_mul]

/-- The double mean of the form as a double sum over the tiles. -/
theorem form_resum (hs : IsSpinSymmetric ν) (hw : w.support ⊆ box r) (n : Normal) (m : ℤ)
    (P : Window) (l : ℕ) :
    ∑ a ∈ w.support, w a * ∑ b ∈ w.support, w b * form i j ν (slide a P) (slide a (plateau l))
      (reflect n m (slide b P)) (reflect n m (slide b (plateau l))) =
    ((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ * ∑ d ∈ box (2 ^ (l + 3) + r),
      (((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ * ∑ c ∈ box (2 ^ (l + 3) + r),
        form i j ν (share w P l c) (tile (2 ^ (l - 8)) c) (reflect n m (share w P l d))
          (reflect n m (tile (2 ^ (l - 8)) d))) := by
  have h1 (a : Site) := resum hw
    (formRight i j hs n m (slide a P) (slide a (plateau l))) P l
  have h2 (d : Site) := resum hw (formLeft i j hs (reflect n m (share w P l d))
    (reflect n m (tile (2 ^ (l - 8)) d))) P l
  simp only [formRight, formLeft, LinearMap.mk₂_apply] at h1 h2
  simp only [h1, ← h2]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => by ring

theorem abs_form_resum_le (hs : IsSpinSymmetric ν) (hw : w.support ⊆ box r) (n : Normal) (m : ℤ)
    (P : Window) (l : ℕ) (he : ∀ c ∈ box (2 ^ (l + 3) + r), ∀ d ∈ box (2 ^ (l + 3) + r),
      |form i j ν (share w P l c) (tile (2 ^ (l - 8)) c) (reflect n m (share w P l d))
        (reflect n m (tile (2 ^ (l - 8)) d))| ≤ e) :
    |∑ a ∈ w.support, w a * ∑ b ∈ w.support, w b * form i j ν (slide a P) (slide a (plateau l))
      (reflect n m (slide b P)) (reflect n m (slide b (plateau l)))| ≤
    (((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ * (box (2 ^ (l + 3) + r)).card) ^ 2 * e := by
  have hk : (0:ℝ) ≤ ((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ := by positivity
  rw [form_resum hs hw, abs_mul, abs_of_nonneg hk]
  calc _ ≤ ((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ * ∑ d ∈ box (2 ^ (l + 3) + r),
        (((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ * ∑ c ∈ box (2 ^ (l + 3) + r), e) := by
        refine mul_le_mul_of_nonneg_left ?_ hk
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [abs_mul, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c hc => he c hc d hd)) hk
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring

theorem mirror_zero (m : ℤ) (x : Site) : (Normal.axis 0).mirror m x 0 = m - x 0 := by
  change x 0 + (m - 2 * x 0) * (Pi.single 0 1 : Site) 0 = _
  rw [Pi.single_eq_same]
  ring

theorem mirror_other (m : ℤ) (x : Site) {k : Fin 3} (hk : k ≠ 0) :
    (Normal.axis 0).mirror m x k = x k := by
  change x k + (m - 2 * x 0) * (Pi.single 0 1 : Site) k = _
  rw [Pi.single_eq_of_ne hk, mul_zero, add_zero]

theorem mirror_mem (hx : x ∈ (reflect (.axis 0) m f).support) :
    (Normal.axis 0).mirror m x ∈ f.support := by
  rwa [Finsupp.mem_support_iff, reflect_apply, ← Finsupp.mem_support_iff] at hx

theorem reflect_support {b : ℕ} (hf : f.support ⊆ box a) (hm : |m| ≤ b) :
    (reflect (.axis 0) m f).support ⊆ box (a + b) := fun x hx => by
  have h1 := mem_box.mp (hf (mirror_mem hx))
  have h2 := abs_le.mp hm
  refine mem_box.mpr fun k => ?_
  have h3 := h1 k
  push_cast
  by_cases hk : k = 0
  · subst hk
    rw [mirror_zero] at h3
    omega
  · rw [mirror_other m x hk] at h3
    omega

theorem slide_low (hf : ∀ z ∈ f.support, z 0 ≤ t) (hy : y ∈ box r) :
    ∀ z ∈ (slide y f).support, z 0 ≤ t + r := fun z hz => by
  rw [Finsupp.mem_support_iff, slide_apply, ← Finsupp.mem_support_iff] at hz
  have h1 := hf _ hz
  have h2 := (mem_box.mp hy 0).2
  rw [Pi.sub_apply] at h1
  omega

theorem reflect_high (hf : ∀ z ∈ f.support, z 0 ≤ t) :
    ∀ z ∈ (reflect (.axis 0) m f).support, m - t ≤ z 0 := fun z hz => by
  have h1 := hf _ (mirror_mem hz)
  rw [mirror_zero] at h1
  omega

theorem le_rad_sub {D : ℕ} {s : ℤ} (hx : x 0 ≤ s) (hy : s + D ≤ y 0) :
    D ≤ Radial.rad (y - x) ∧ D ≤ Radial.rad (x - y) := by
  have h1 := Radial.natAbs_le_rad (y - x) 0
  have h2 := Radial.natAbs_le_rad (x - y) 0
  rw [Pi.sub_apply] at h1 h2
  constructor <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
