module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergyBasic
public import ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The sampled test and its sampled continuum Laplacian lie in a common
lattice box. Taking the nearest neighbours for the discrete Laplacian
enlarges the box by one site on each face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

def stencilWindow (R : Scale) (f : RealTest) (hf : HasCompactSupport (⇑f)) : Finset Site :=
  neighborhood (compactSample R f hf).support ∪
    (compactSample R (negativeLaplace f) (hasCompactSupport_negativeLaplace hf)).support

theorem neighborhood_subset_stencilWindow (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    neighborhood (compactSample R f hf).support ⊆ stencilWindow R f hf :=
  Finset.subset_union_left

theorem negativeLaplace_support_subset_stencilWindow (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    (compactSample R (negativeLaplace f) (hasCompactSupport_negativeLaplace hf)).support ⊆
      stencilWindow R f hf :=
  Finset.subset_union_right

theorem support_subset_stencilWindow (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    (compactSample R f hf).support ⊆ stencilWindow R f hf :=
  (subset_neighborhood _).trans (neighborhood_subset_stencilWindow R f hf)

private theorem neighborhood_subset_succ_box {S : Finset Site} {r : ℕ} (h : S ⊆ box r) :
    neighborhood S ⊆ box (r+1) := by
  refine Finset.union_subset (h.trans (Pressure.box_succ r)) (Finset.union_subset ?_ ?_)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Pressure.incident_subset r (incident_mono h he))).1
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    rcases mem_incident.mp he with hs | ht
    · exact (Pressure.step_mem_box_succ (h hs) e.2).1
    · exact Pressure.box_succ r (h ht)

private theorem compactSample_support_subset_box (R : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) {M : ℝ} (hM : ∀ y ∈ tsupport (⇑f), ‖y‖ ≤ M) :
    (compactSample R f hf).support ⊆ box ⌈M * R.val⌉₊ := by
  intro x hx
  rw [Finsupp.mem_support_iff,compactSample_apply] at hx
  have hn := hM _ (subset_tsupport (⇑f) (Function.mem_support.mpr hx))
  apply (Pressure.box_mem_iff _ _).mpr
  intro i
  have h := (norm_le_pi_norm (samplePoint R x) i).trans hn
  rw [samplePoint,Real.norm_eq_abs,abs_div,abs_of_pos R.property,div_le_iff₀ R.property] at h
  exact_mod_cast abs_le.mp (h.trans (Nat.le_ceil _))

theorem exists_stencilWindow_bound (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : Scale, 1 ≤ R.val →
      ((stencilWindow R f hf).card : ℝ) ≤ C * R.val^3 := by
  have hg := hasCompactSupport_negativeLaplace hf
  obtain ⟨M,hM,H⟩ := (hf.isCompact.union hg.isCompact).isBounded.exists_pos_norm_le
  refine ⟨(2*M+5)^3,by positivity,fun R hR => ?_⟩
  let r := ⌈M * R.val⌉₊
  have hf' := compactSample_support_subset_box R f hf (M := M) (fun y hy => H y (.inl hy))
  have hg' := compactSample_support_subset_box R (negativeLaplace f) hg (M := M)
    (fun y hy => H y (.inr hy))
  have hs : stencilWindow R f hf ⊆ box (r+1) :=
    Finset.union_subset (neighborhood_subset_succ_box hf') (hg'.trans (Pressure.box_succ r))
  have hr : (r : ℝ) < M * R.val + 1 := Nat.ceil_lt_add_one (mul_nonneg hM.le R.property.le)
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [Pressure.box_card,← mul_pow]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hr,hR]) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
