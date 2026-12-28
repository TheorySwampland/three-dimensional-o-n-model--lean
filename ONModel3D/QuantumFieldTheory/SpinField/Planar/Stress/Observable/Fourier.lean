module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Moment
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Ring

/-!
# Finite trigonometric tests separate spin patterns

The real linear span of the phase-shifted cosines is an algebra, since
the product of two of them involves the sum and difference charges.
It is uniformly dense on each fixed finite region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Charge

open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {Λ : Finset Site}

/-- Phase-shifted real character restricted to a pattern. -/
def wave (Λ : Finset Site) (k : Site →₀ ℤ) (z : Circle) : C(Pattern 2 Λ, ℝ) :=
  ⟨fun η => XY.re (phase k (fillRegion Λ (exterior 0) η) * z),
    XY.continuous_re.comp (((continuous_phase k).comp (continuous_fill Λ (exterior 0))).mul
      continuous_const)⟩

theorem observe_wave {k : Site →₀ ℤ} (hk : k.support ⊆ Λ) (z : Circle) :
    (observe (wave Λ k z) : Observable) = XY.re z • cosine k - XY.im z • sine k := by
  funext σ
  have he : phase k (fillRegion Λ (exterior 0) (fun i => σ i.val)) = phase k σ := by
    refine Finsupp.prod_congr fun x hx => ?_
    simp only [fillRegion, dite_eq_left (hk hx)]
  change XY.re (phase k (fillRegion Λ (exterior 0) (fun i => σ i.val)) * z) =
    XY.re z * XY.re (phase k σ) - XY.im z * XY.im (phase k σ)
  rw [he, mul_comm, XY.real_mul]

theorem wave_zero (Λ : Finset Site) : wave Λ 0 1 = 1 := by
  ext η
  simp [wave, phase, XY.re]

theorem wave_mul (Λ : Finset Site) (k l : Site →₀ ℤ) (z v : Circle) :
    wave Λ k z * wave Λ l v = (1 / 2 : ℝ) •
      (wave Λ (k + l) (z * v) + wave Λ (k - l) (z / v)) := by
  ext η
  let σ := fillRegion Λ (exterior (N := 2) 0) η
  change XY.re (phase k σ * z) * XY.re (phase l σ * v) =
    1 / 2 * (XY.re (phase (k + l) σ * (z * v)) + XY.re (phase (k - l) σ * (z / v)))
  rw [phase_add, phase_sub, mul_mul_mul_comm, ← mul_div_mul_comm,
    XY.real_mul (phase k σ * z), XY.real_div]
  ring

/-- The support condition keeps every test in the same pattern space. -/
def waves (Λ : Finset Site) : Set C(Pattern 2 Λ, ℝ) :=
  {F | ∃ k : Site →₀ ℤ, k.support ⊆ Λ ∧ ∃ z : Circle, F = wave Λ k z}

private theorem span_one (Λ : Finset Site) :
    (1 : C(Pattern 2 Λ, ℝ)) ∈ Submodule.span ℝ (waves Λ) :=
  Submodule.subset_span ⟨0, by simp, 1, (wave_zero Λ).symm⟩

private theorem span_mul (F G : C(Pattern 2 Λ, ℝ)) (hF : F ∈ Submodule.span ℝ (waves Λ))
    (hG : G ∈ Submodule.span ℝ (waves Λ)) : F * G ∈ Submodule.span ℝ (waves Λ) := by
  let P := Submodule.span ℝ (waves Λ)
  refine Submodule.span_induction₂ (p := fun f g _ _ => f * g ∈ P)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hF hG
  · rintro _ _ ⟨k, hk, z, rfl⟩ ⟨l, hl, v, rfl⟩
    rw [wave_mul]
    exact P.smul_mem _ (P.add_mem
      (Submodule.subset_span ⟨k + l, Finsupp.support_add.trans (Finset.union_subset hk hl), _, rfl⟩)
      (Submodule.subset_span ⟨k - l, Finsupp.support_sub.trans (Finset.union_subset hk hl), _, rfl⟩))
  · intro f _
    rw [zero_mul]
    exact P.zero_mem
  · intro f _
    rw [mul_zero]
    exact P.zero_mem
  · intro f g u _ _ _ h₁ h₂
    rw [add_mul]
    exact P.add_mem h₁ h₂
  · intro f g u _ _ _ h₁ h₂
    rw [mul_add]
    exact P.add_mem h₁ h₂
  · intro a f g _ _ h
    rw [smul_mul_assoc]
    exact P.smul_mem a h
  · intro a f g _ _ h
    rw [mul_smul_comm]
    exact P.smul_mem a h

theorem wave_separates {η ξ : Pattern 2 Λ} (h : η ≠ ξ) :
    ∃ F ∈ waves Λ, F η ≠ F ξ := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  obtain ⟨z, hz⟩ := XY.exists_align ((XY.point (η x) : ℂ) - XY.point (ξ x))
  have hd : (delta x.val).support ⊆ Λ := by simp [delta, x.property]
  refine ⟨_, ⟨_, hd, z, rfl⟩, fun he => hx (XY.point.injective (Subtype.ext ?_))⟩
  have he' (τ : Pattern 2 Λ) :
      wave Λ (delta x.val) z τ = ((XY.point (τ x) : ℂ) * (z : ℂ)).re := by
    simp [wave, phase_delta, fillRegion, x.property, XY.re]
  have hr := congrArg Complex.re hz
  rw [sub_mul, Complex.sub_re, ← he', ← he', he, sub_self, Complex.ofReal_re] at hr
  exact sub_eq_zero.mp (norm_eq_zero.mp hr.symm)

theorem dense_span_waves (Λ : Finset Site) :
    Dense (Submodule.span ℝ (waves Λ) : Set C(Pattern 2 Λ, ℝ)) := by
  let A := (Submodule.span ℝ (waves Λ)).toSubalgebra (span_one Λ) span_mul
  have hs : A.SeparatesPoints := by
    intro η ξ h
    obtain ⟨F, hF, he⟩ := wave_separates h
    have hm : F ∈ A := Submodule.subset_span hF
    exact ⟨_, ⟨F, hm, rfl⟩, he⟩
  exact fun F => ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hs F

theorem eq_of_wave {L M : C(Pattern 2 Λ, ℝ) →L[ℝ] ℝ}
    (he : ∀ k : Site →₀ ℤ, k.support ⊆ Λ → ∀ z, L (wave Λ k z) = M (wave Λ k z)) :
    L = M := by
  have hs : Submodule.span ℝ (waves Λ) ≤ LinearMap.ker (L - M).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, z, rfl⟩
    exact sub_eq_zero.mpr (he k hk z)
  exact ContinuousLinearMap.ext fun F =>
    closure_minimal (s := (Submodule.span ℝ (waves Λ) : Set C(Pattern 2 Λ, ℝ)))
      (t := {G | L G = M G}) (fun _ h => sub_eq_zero.mp (hs h))
      (isClosed_eq L.continuous M.continuous) (dense_span_waves Λ F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Charge
end
