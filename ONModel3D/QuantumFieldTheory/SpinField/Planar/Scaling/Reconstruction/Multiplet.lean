module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Spatial
import Mathlib.Analysis.Complex.Exponential

/-! A change of field unit acts on a word of length n by the nth power.
The two positivity forms use the same change on each of their test blocks.
The growth bounds are uniform in the labels, as in the original unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom

variable {d : ℕ} {Label : Type} {W : JointDistribution d Label}

private theorem cluster_smul (hc : Vacuum.Cluster W) (c : Spacing) :
    Vacuum.Cluster (fun n l => (c.val : ℂ) ^ n • W n l) := by
  intro n m l b f g ε hε
  obtain ⟨R, hR, h⟩ := hc n m l b ((c.val : ℂ) ^ n • f) ((c.val : ℂ) ^ m • g) ε hε
  refine ⟨R, hR, fun a ha ha' t ht => ?_⟩
  have hh := h a ha ha' ((c.val : ℂ) ^ (n + m) • t) (by
    intro x
    simp only [smul_apply, smul_eq_mul, ht, pow_add]
    exact mul_mul_mul_comm _ _ _ _)
  simpa only [map_smul, smul_apply] using hh

/-- The OS II estimate absorbs the change of unit into one extra factorial. -/
theorem osMultiplet_smul (h : IsOSMultiplet W) (c : Spacing) :
    IsOSMultiplet (fun n l => (c.val : ℂ) ^ n • W n l) where
  normalized l f := by simp only [pow_zero, one_smul, h.normalized]
  reality n l f g he := by
    simp only [smul_apply, smul_eq_mul, map_mul, map_pow, Complex.conj_ofReal, h.reality n l f g he]
  growth := by
    obtain ⟨s, A, γ, hs, hA, hb⟩ := h.growth
    refine ⟨s, Real.exp c.val * A, 1 + γ, hs, mul_pos (Real.exp_pos _) hA, ?_⟩
    intro n hn l f
    have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hp : c.val ^ n ≤ Real.exp c.val * (n.factorial : ℝ) :=
      (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp c.val c.property.le n)
    rw [smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg c.property.le, Real.rpow_add hf, Real.rpow_one]
    exact (mul_le_mul hp (hb n hn l f) (norm_nonneg _) (mul_pos (Real.exp_pos _) hf).le).trans_eq
      (by ac_rfl)
  euclidean n l Q a hQ f g he := by rw [smul_apply, smul_apply, h.euclidean n l Q a hQ f g he]
  positive := by
    intro k n l f hf t ht
    have hs (i : Fin k) :
        tsupport ⇑((c.val : ℂ) ^ n i • f i) ⊆ orderedPositiveTimeRegion d (n i) :=
      (tsupport_smul_subset_right (fun _ => (c.val : ℂ) ^ n i) ⇑(f i)).trans (hf i)
    have hp := h.positive k n l (fun i => (c.val : ℂ) ^ n i • f i) hs
      (fun i j => (c.val : ℂ) ^ (n i + n j) • t i j) (by
        intro i j x
        simp only [smul_apply, smul_eq_mul, ht i j x, map_mul, map_pow, Complex.conj_ofReal, pow_add]
        exact mul_mul_mul_comm _ _ _ _)
    simpa only [map_smul, smul_apply] using hp
  symmetric n l σ f g he := by rw [smul_apply, smul_apply, h.symmetric n l σ f g he]
  cluster := cluster_smul h.cluster c

private theorem positive_smul (h : JointPositiveDefinite W) (c : Spacing) :
    JointPositiveDefinite (fun n l => (c.val : ℂ) ^ n • W n l) := by
  intro k n l f t ht
  have hp := h k n l (fun i => (c.val : ℂ) ^ n i • f i)
    (fun i j => (c.val : ℂ) ^ (n i + n j) • t i j) (by
      intro i j x
      simp only [smul_apply, smul_eq_mul, ht i j x, map_mul, map_pow, Complex.conj_ofReal, pow_add]
      exact mul_mul_mul_comm _ _ _ _)
  simpa only [map_smul, smul_apply] using hp

/-- Positivity and locality of the scaled words give a common vacuum for all labels. -/
theorem wightmanMultiplet_smul (h : IsWightmanMultiplet W) (c : Spacing) :
    IsWightmanMultiplet (fun n l => (c.val : ℂ) ^ n • W n l) := by
  let V : JointDistribution d Label := fun n l => (c.val : ℂ) ^ n • W n l
  have hn : ∀ (l : Fin 0 → Label) (f : Test d 0), V 0 l f = f 0 := by
    intro l f
    simp only [V, pow_zero, one_smul, h.normalized]
  have hh : Vacuum.Hermitian V := by
    intro n l f g he
    simp only [V, smul_apply, smul_eq_mul, map_mul, map_pow, Complex.conj_ofReal,
      h.hermitian n l f g he]
  have hl : Vacuum.Locality V := by
    intro n l i hi f g j hs he
    exact congrArg (fun z : ℂ => (c.val : ℂ) ^ n • z) (h.locality n l i hi f g hs he)
  have hp : JointPositiveDefinite V := positive_smul h.positive c
  refine {
    normalized := hn
    hermitian := hh
    growth := ?_
    translation := ?_
    lorentz := ?_
    positive := hp
    locality := hl
    cluster := cluster_smul h.cluster c
    spectral := ?_
    vacuum := Vacuum.hasCommonVacuum hn hh hp hl
  }
  · obtain ⟨w, A, B, hw, hA, hB, hb⟩ := h.growth
    have hmax : 1 ≤ max 1 c.val := le_max_left _ _
    refine ⟨w, A, max 1 c.val * B, hw, hA, mul_pos (zero_lt_one.trans_le hmax) hB, ?_⟩
    intro n hpos l f
    have hpow : c.val ^ n ≤ max 1 c.val ^ (n ^ 2) :=
      (pow_le_pow_left₀ c.property.le (le_max_right _ _) n).trans
        (pow_le_pow_right₀ hmax (Nat.le_self_pow (by decide : 2 ≠ 0) n))
    rw [smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg c.property.le, mul_pow]
    exact (mul_le_mul hpow (hb n hpos l f) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hmax) _)).trans_eq (by ac_rfl)
  · intro n l a f g he
    rw [smul_apply, smul_apply, h.translation n l a f g he]
  · intro n l L hL f g he
    rw [smul_apply, smul_apply, h.lorentz n l L hL f g he]
  · intro n l
    obtain ⟨w, hw, hs⟩ := h.spectral n l
    refine ⟨(c.val : ℂ) ^ (n + 1) • w, fun f => ?_, fun φ hφ => ?_⟩
    · obtain ⟨g, hg, he⟩ := hw f
      exact ⟨g, hg, by rw [smul_apply, smul_apply, he]⟩
    · rw [smul_apply, hs φ hφ, smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
