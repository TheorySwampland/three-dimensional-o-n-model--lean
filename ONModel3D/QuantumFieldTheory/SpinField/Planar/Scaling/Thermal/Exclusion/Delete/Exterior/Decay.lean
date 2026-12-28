module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition

/-! Apply radial inversion in units of the probe radius. A bounded
extension gives the physical power estimate. A finite collection of
rough bounds on special conformal derivatives suffices for it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Radial (inverted jet)
variable {M a : ℝ} {n : ℕ}

def scaled (s d : ℝ) (F : ℝ → ℝ) (y : ℝ) := s ^ d * F (s * y)

theorem rescale (F : ℝ → ℝ) (d : ℝ) (hs : 0 < s) {y : ℝ} (hy : 0 < y) :
    s ^ d * inverted d (scaled s d F) (s / y) = y ^ (2 * d) * F y := by
  have he : s * (s / y)⁻¹ = y := by field_simp
  have h₂ : s ^ (2 * d) = s ^ d * s ^ d := by rw [two_mul,Real.rpow_add hs]
  rw [inverted,scaled,he,Real.rpow_neg (div_pos hs hy).le,Real.div_rpow hs.le hy.le,h₂]
  field_simp

theorem Decay.of_inverted (ha : 0 < a) (hc : 0 < C)
    (h : ∀ s : ℝ, 0 < s → ∀ X : ι → Observable, Probe l N s X →
      ∃ F : ℝ → ℝ,
        (∀ y : ℝ, a⁻¹ * s < y → Tendsto (pairing X V y) (m.curry l) (𝓝 (F y))) ∧
        ∀ x ∈ Set.Ioo 0 a, |inverted d (scaled s d F) x| ≤ C) :
    Decay l m N V d C a⁻¹ := by
  refine ⟨hc,?_⟩
  intro s hs X hx y hy hL
  obtain ⟨F,hF,hu⟩ := h s hs X hx
  have ht : s / y < a := (div_lt_iff₀ hy).mpr ((inv_mul_lt_iff₀ ha).mp hL)
  refine ⟨F y,hF y hL,?_⟩
  rw [Real.rpow_neg hy.le,← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos hy _)]
  have he := congrArg abs (rescale F d hs hy)
  rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs _),
    abs_of_pos (Real.rpow_pos_of_pos hy _)] at he
  exact he.symm.trans_le ((mul_le_mul_of_nonneg_left (hu _ ⟨div_pos hs hy,ht⟩)
    (Real.rpow_pos_of_pos hs _).le).trans_eq (mul_comm _ _))

theorem Decay.of_jet (ha : 0 < a) (ha' : a ≤ 1) (hm : 0 < M) (hn : d ≤ n)
    (h : ∀ s : ℝ, 0 < s → ∀ X : ι → Observable, Probe l N s X →
      ∃ F : ℝ → ℝ,
        (∀ y : ℝ, a⁻¹ * s < y → Tendsto (pairing X V y) (m.curry l) (𝓝 (F y))) ∧
        (∀ y : ℝ, a⁻¹ ≤ y → AnalyticAt ℝ (scaled s d F) y) ∧
        ∀ k : ℕ, k ≤ n + 1 → ∀ y : ℝ, a⁻¹ ≤ y →
          |jet d (scaled s d F) k y| ≤ M * y ^ (-d)) :
    Decay l m N V d (Radial.cost a d M n) a⁻¹ := by
  refine Decay.of_inverted ha (Radial.cost_pos ha hm d n) ?_
  intro s hs X hx
  obtain ⟨F,hF,hf,hj⟩ := h s hs X hx
  exact ⟨F,hF,fun _ hu => (Radial.growth ha hf hj).bounded ha' hm.le hn hu.1 hu.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
