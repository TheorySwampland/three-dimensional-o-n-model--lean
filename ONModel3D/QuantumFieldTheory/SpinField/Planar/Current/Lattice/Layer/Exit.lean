module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-!
# Decay of the correlation in the units of the field

The correlation at a large physical distance, multiplied by the square of the
unit of the field, is small uniformly in the spacing. This follows from the
bound at distance one and the regular variation of the unit. The total weight
of a smeared field on a bounded window is at most a constant times the unit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTModel.ONModel3D.StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (axial axial_nonneg)
open Stress.Fixed.Construction (magnetic_lattice_bound tendsto_inverse_magnetic_ratio)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- The scaled correlation is small at large physical distance. -/
theorem axial_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a : Spacing in atBot, ∀ R : ℕ, L ≤ a.val * R →
      (z a).val ^ 2 * axial ν R ≤ η := by
  obtain ⟨C, hC, hc⟩ := magnetic_lattice_bound hν hS h (p := 2) (by linarith only [h.upper])
  let T : ℝ := max 1 (8 * C / η)
  have hT : 1 ≤ T := le_max_left _ _
  have hT₀ : 0 < T := one_pos.trans_le hT
  have hT' : 8 * C ≤ η * T := by
    rw [mul_comm η T]
    exact (div_le_iff₀ hη).mp (le_max_right _ _)
  let t : Spacing := ⟨T⁻¹, inv_pos.mpr hT₀⟩
  have hp : (0 : ℝ) < t.val ^ Δ := Real.rpow_pos_of_pos t.property Δ
  have hl := (tendsto_inverse_magnetic_ratio hν hS h t).eventually_le_const
    (by linarith only [hp] : t.val ^ Δ < 2 * t.val ^ Δ)
  refine ⟨T, hT₀, ?_⟩
  filter_upwards [hl, (Dilation.tendsto_mesh t).eventually hc] with a h₁ h₂ R hR
  let u := Dilation.mesh t a
  have hu : 0 < (z u).val := (z u).property
  have h₃ : (z a).val ≤ 2 * t.val ^ Δ * (z u).val := (div_le_iff₀ hu).mp h₁
  have h₄ : (z a).val ^ 2 ≤ 4 * (t.val ^ Δ) ^ 2 * (z u).val ^ 2 :=
    (pow_le_pow_left₀ (z a).property.le h₃ 2).trans_eq (by ring)
  have h₅ : (t.val ^ Δ) ^ 2 ≤ T⁻¹ := by
    rw [← Real.rpow_mul_natCast t.property.le]
    refine (Real.rpow_le_rpow_of_exponent_ge t.property (inv_le_one_of_one_le₀ hT)
      (by push_cast; linarith only [h.lower] : (1 : ℝ) ≤ Δ * (2 : ℕ))).trans_eq ?_
    rw [Real.rpow_one]
  have h₆ : (z u).val ^ 2 * axial ν R ≤ 2 * C := by
    have hx := h₂ (Pi.single 0 (R : ℤ))
    refine hx.trans ?_
    have hn : ‖(Pi.single 0 (R : ℤ) : Site)‖ = R := by
      rw [Pi.norm_single, Int.norm_natCast]
    have hb : 1 ≤ u.val * (‖(Pi.single 0 (R : ℤ) : Site)‖ + 1) := by
      rw [hn]
      change 1 ≤ T⁻¹ * a.val * ((R : ℝ) + 1)
      rw [mul_assoc, le_inv_mul_iff₀ hT₀, mul_one]
      have := a.property.le
      linarith only [hR, this]
    have hq := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num : (-2 : ℝ) ≤ 0)
    have hm := mul_le_mul_of_nonneg_left hq hC.le
    change C * (1 + (u.val * (‖(Pi.single 0 (R : ℤ) : Site)‖ + 1)) ^ (-2 : ℝ)) ≤ _
    linarith only [hm]
  have hx := axial_nonneg hν R
  calc
    (z a).val ^ 2 * axial ν R ≤ 4 * (t.val ^ Δ) ^ 2 * (z u).val ^ 2 * axial ν R :=
      mul_le_mul_of_nonneg_right h₄ hx
    _ = 4 * (t.val ^ Δ) ^ 2 * ((z u).val ^ 2 * axial ν R) := by ring
    _ ≤ 4 * T⁻¹ * (2 * C) := mul_le_mul (mul_le_mul_of_nonneg_left h₅ (by norm_num)) h₆
      (mul_nonneg (sq_nonneg _) hx) (by positivity)
    _ = 8 * C / T := by ring
    _ ≤ η := (div_le_iff₀ hT₀).mpr hT'

/-- The total weight of a smeared field. -/
theorem size_total {a : Spacing} (ha : a.val ≤ 1) {B R : ℝ} (hB : 0 ≤ B) (Λ : Finset Site)
    {p : Site → Fin 2 → ℝ} (hp : ∀ c, Loaded z a B R fun x => p x c) :
    (∑ x : ↥Λ, size (fun y : ↥Λ => p y.val) x) ≤ 2 * B * (2 * |R| + 1) ^ 3 * (z a).val := by
  let m := ⌊|R| / a.val⌋₊
  have ha' : 0 < a.val := a.property
  have hm : (m : ℝ) * a.val ≤ |R| := (le_div_iff₀ ha').mp (Nat.floor_le (by positivity))
  have hc := mesh_pos z a
  have hx (x : Site) (hx : x ∉ box m) (c : Fin 2) : p x c = 0 := by
    by_contra h₀
    refine hx ((Pressure.box_mem_iff _ _).mpr fun i => ?_)
    have h₁ : (((x i).natAbs : ℕ) : ℝ) ≤ |R| / a.val := by
      rw [le_div_iff₀ ha', mul_comm, Nat.cast_natAbs, Int.cast_abs]
      refine (mul_le_mul_of_nonneg_left ?_ ha'.le).trans (((hp c).support x h₀).trans (le_abs_self R))
      rw [← Int.norm_eq_abs]
      exact norm_le_pi_norm x i
    have h₂ := Nat.le_floor h₁
    change (x i).natAbs ≤ m at h₂
    omega
  have h₁ : (∑ x : ↥Λ, size (fun y : ↥Λ => p y.val) x) = ∑ x ∈ Λ, ∑ c, |p x c| :=
    Finset.sum_coe_sort Λ fun x => ∑ c, |p x c|
  have h₂ : (∑ x ∈ Λ, ∑ c, |p x c|) ≤ ∑ x ∈ box m, ∑ c, |p x c| := by
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := Λ) (s₂ := box m)) fun x h₀ hn =>
      Finset.sum_eq_zero fun c _ => by
        rw [hx x (fun hb => hn (Finset.mem_inter.mpr ⟨h₀, hb⟩)) c, abs_zero]]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x _ _ =>
      Finset.sum_nonneg fun c _ => abs_nonneg _
  have h₃ : (∑ x ∈ box m, ∑ c, |p x c|) ≤ ∑ _x ∈ box m, 2 * (B * mesh z a) :=
    Finset.sum_le_sum fun x _ => by
      rw [Fin.sum_univ_two, two_mul]
      exact add_le_add ((hp 0).bound x) ((hp 1).bound x)
  rw [Finset.sum_const, nsmul_eq_mul, Pressure.box_card] at h₃
  rw [h₁]
  refine h₂.trans (h₃.trans ?_)
  have h₄ : ((2 * (m : ℝ) + 1) * a.val) ^ 3 ≤ (2 * |R| + 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hm, ha]) 3
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by have := (z a).property.le; positivity :
    0 ≤ 2 * B * (z a).val)
  unfold mesh
  push_cast
  linarith only [h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
