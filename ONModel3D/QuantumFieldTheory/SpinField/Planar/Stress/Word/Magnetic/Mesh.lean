module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh

/-! # Dyadic comparison of vanishing meshes -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Magnetic (mesh)
open NonGaussian.Harmonic.Spatial (point Lift)
open scoped Topology

namespace Magnetic

variable {a : ℕ → Spacing} {v : ℕ → ℕ} {r : ℝ}

/-- Select a dyadic mesh along a subsequence on which the two physical units
have a finite, strictly positive limiting ratio. -/
theorem dyadic_subsequence (ha : Vanishing a) :
    ∃ (φ v : ℕ → ℕ) (r : ℝ), StrictMono φ ∧ Tendsto v atTop atTop ∧ 0 < r ∧
      Tendsto (fun k => (mesh (v k)).val / (a (φ k)).val) atTop (𝓝 r) := by
  choose m hm hm' using fun k =>
    exists_nat_pow_near (le_max_left (1 : ℝ) (a k).val⁻¹) one_lt_two
  have ht : Tendsto (fun k => (a k).val⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun k => (a k).property⟩)
  have hv : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop ((2 : ℝ) ^ n))] with k hk
    have hs := (hk.trans (le_max_right _ _)).trans_lt (hm' k)
    exact le_of_not_gt fun hn =>
      hs.not_ge (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hn))
  have hu : ∀ᶠ k in atTop, (mesh (m k)).val / (a k).val ∈ Set.Icc (1 : ℝ) 2 := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with k hk
    have h₁ := hm k
    have h₂ := hm' k
    rw [max_eq_right hk] at h₁ h₂
    rw [pow_succ, mul_comm] at h₂
    have he : (mesh (m k)).val / (a k).val = (a k).val⁻¹ / (2 : ℝ) ^ m k :=
      mul_comm _ _
    rw [he]
    exact ⟨(one_le_div (by positivity)).mpr h₁, (div_le_iff₀ (by positivity)).mpr h₂.le⟩
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  exact ⟨φ, m ∘ φ, r, hφ, hv.comp hφ.tendsto_atTop, one_pos.trans_le hr.1, hlim⟩

theorem position_change (a b : Spacing) (x : Site) :
    position b x = (b.val / a.val) • position a x := by
  funext i
  simp only [position, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ a.property.ne']

/-- Keep the same lattice sites, rescaling each limiting position by the common ratio. -/
theorem lift_of_ratio {n : ℕ} {x : ℕ → Fin n → Site} {y : Config 2 n}
    (hr : Tendsto (fun k => (mesh (v k)).val / (a k).val) atTop (𝓝 r))
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Lift atTop v x (fun i => r • y i) := by
  intro i
  exact (hr.smul (tendsto_pi_nhds.mp hx i)).congr fun k =>
    (position_change (a k) (mesh (v k)) (x k i)).symm

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
