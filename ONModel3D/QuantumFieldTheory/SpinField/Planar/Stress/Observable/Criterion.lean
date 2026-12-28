module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Antipodal

/-!
# Determination of the signed response by neutral charges

Equality on integer charges of total zero extends to continuous patterns
by trigonometric approximation and to all bounded Borel cylinder probes
by a single Gibbs update. The two responses may be tested at distinct
translations. Cubic covariance reduces translation invariance to a single
coordinate step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian StatisticalMechanics MeasureTheory Charge
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {X U V : Observable} {c d : Part} {L M : Observable → Tensor} {δ ε : ℝ}

theorem IsCylinderProbe.cubic (hX : IsCylinderProbe X)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    IsCylinderProbe (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) := by
  obtain ⟨hX, r, hr⟩ := hX
  refine ⟨hX.reindex _, r, ?_⟩
  intro σ τ e
  exact hr fun x hx => e _ (signedPermutation_mem_box π s hx)

namespace IsCylinderDual

private theorem comp_shift_zero (X : Observable) : X ∘ shift 0 = X := by
  funext σ
  rw [Function.comp_apply, show shift 0 σ = σ by funext y; simp [shift]]

theorem eq_shifted_of_neutral (hL : IsCylinderDual c U L) (hM : IsCylinderDual d V M)
    (hL' : HasCylinderDensityBound L δ) (hM' : HasCylinderDensityBound M ε) (a b : Site)
    (he : ∀ k, total k = 0 → L (cosine k ∘ shift a) = M (cosine k ∘ shift b))
    (hX : IsCylinderProbe X) : L (X ∘ shift a) = M (X ∘ shift b) := by
  obtain ⟨r, hr⟩ := hX.2
  obtain ⟨R, hR⟩ := (hX.gibbsAverage (box r)).2
  obtain ⟨F, hF⟩ := exists_observe (continuous_gibbsAverage hX.1 hr) hR
  rw [← hL.shifted_gibbs hX a (box r), ← hM.shifted_gibbs hX b (box r), ← hF]
  ext i j
  obtain ⟨A, hA⟩ := hL.shifted_form hL' (box R) a i j
  obtain ⟨B, hB⟩ := hM.shifted_form hM' (box R) b i j
  have hab : A = B := by
    apply eq_of_wave
    intro k hk z
    rw [hA, hB, hL.shifted_wave hk, hM.shifted_wave hk]
    by_cases ht : total k = 0
    · rw [he _ ht]
    · rw [hL.shifted_cosine_zero ht, hM.shifted_cosine_zero ht]
  rw [← hA, ← hB, hab]

theorem eq_of_neutral (hL : IsCylinderDual c U L) (hM : IsCylinderDual d V M)
    (hL' : HasCylinderDensityBound L δ) (hM' : HasCylinderDensityBound M ε)
    (he : ∀ k, total k = 0 → L (cosine k) = M (cosine k))
    (hX : IsCylinderProbe X) : L X = M X := by
  simpa only [comp_shift_zero] using
    hL.eq_shifted_of_neutral hM hL' hM' 0 0 (by simpa only [comp_shift_zero] using he) hX

private theorem step_of_first (h : IsCylinderDual c U L)
    (hs : ∀ X, IsCylinderProbe X → L (X ∘ shift (Pi.single 0 1)) = L X)
    (hX : IsCylinderProbe X) (i : Fin 3) : L (X ∘ shift (Pi.single i 1)) = L X := by
  let π := Equiv.swap i 0
  let s := fun _ : Fin 3 => true
  let g := signedPermutation π (direction ∘ s)
  let Y := fun σ : SpinConfiguration 2 => X (σ ∘ g)
  have hY : IsCylinderProbe Y := hX.cubic π s
  have hgg (x : Site) : g (g x) = x := by
    funext j
    simp [g, signedPermutation, π, s, direction]
  have hstep (x : Site) : g (Pi.single 0 1 + g x) = Pi.single i 1 + x := by
    funext j
    have hπ : π j = 0 ↔ j = i := by
      rw [← Equiv.eq_symm_apply]
      simp [π]
    simp only [g, signedPermutation, Function.comp_apply, s, direction, Pi.add_apply,
      Pi.single_apply, hπ]
    simp [π]
  have he : (fun σ => (Y ∘ shift (Pi.single 0 1)) (σ ∘ g)) = X ∘ shift (Pi.single i 1) := by
    funext σ
    apply congrArg X
    funext x
    exact congrArg σ (hstep x)
  have hy : (fun σ => Y (σ ∘ g)) = X := by
    funext σ
    apply congrArg X
    funext x
    exact congrArg σ (hgg x)
  rw [← he, h.rotate (hY.shifted _) π s, hs Y hY, ← h.rotate hY π s, hy]

/-- One coordinate step on neutral cosines is sufficient for full
translation invariance, even on discontinuous cylinder functions. -/
theorem translation_iff (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ) :
    (∀ X, IsCylinderProbe X → ∀ a : Site, L (X ∘ shift a) = L X) ↔
      ∀ k, total k = 0 → L (cosine k ∘ shift (Pi.single 0 1)) = L (cosine k) := by
  refine ⟨fun ha k _ => ha _ (cosine_cylinder k) _, ?_⟩
  intro hk X hX a
  have hs (Y : Observable) (hY : IsCylinderProbe Y) :
      L (Y ∘ shift (Pi.single 0 1)) = L Y := by
    simpa only [comp_shift_zero] using
      h.eq_shifted_of_neutral h hb hb (Pi.single 0 1) 0
        (by simpa only [comp_shift_zero] using hk) hY
  have hstep (b : Site) (i : Fin 3) :
      L (X ∘ shift (b + Pi.single i 1)) = L (X ∘ shift b) := by
    have he : X ∘ shift (b + Pi.single i 1) =
        (X ∘ shift b) ∘ shift (Pi.single i 1) := by
      funext σ
      apply congrArg X
      funext x
      simp only [shift, add_comm b (Pi.single i 1), add_assoc]
    rw [he, h.step_of_first hs (hX.shifted b) i]
  simpa only [comp_shift_zero] using PhaseDiagram.constant_of_add_step
    (fun b => L (X ∘ shift b)) hstep a

end IsCylinderDual

theorem Calibrated.signedResponse_translation_iff
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν)
    (hb : Construction.HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) :
    (∀ X, IsCylinderProbe X → ∀ a : Site, signedResponse D c (X ∘ shift a) = signedResponse D c X) ↔
      ∀ k, total k = 0 → signedResponse D c (cosine k ∘ shift (Pi.single 0 1)) =
        signedResponse D c (cosine k) :=
  (h.isCylinderDual hν c).translation_iff (h.signedResponse_density_bound hb zero_lt_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
