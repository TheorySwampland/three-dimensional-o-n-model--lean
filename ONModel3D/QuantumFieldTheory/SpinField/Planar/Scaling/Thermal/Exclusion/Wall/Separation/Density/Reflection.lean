module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ZeroProjection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Borel

/-! For a positive insertion, taking a bounded test before conditioning
cannot increase the second moment beyond the ordinary mirror pairing.
The test can vary at every spacing, and need not lie on a finite table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Stiffness.Markov (given level lower upper mirror reindex)
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {X W : Reading} {D : Set Site} {q : Fin 3} {c : ℤ}

theorem predicted (hX : IsBoundedObservable X) (D : Set Site) :
    given Detection.Positive.Transfer.law D X =ᵐ[vacuum] predictOld D X :=
  ProbabilityTheory.condExp_ae_eq_integral_condExpKernel
    (CenterPlane.observed_le _ _) (hX.integrable Detection.Positive.Transfer.law)

theorem predicted_square (hX : IsBoundedObservable X) (D : Set Site) :
    Integrable (fun σ => predictOld D X σ ^ 2) vacuum := by
  obtain ⟨K,hK⟩ := hX.2
  have hp := projected_test D (show TestBound X K from ⟨hX.1,hK⟩)
  simp_rw [sq]
  exact (hp.mul hp).integrable _

theorem tested_square (hX : IsBoundedObservable X) (hp : ∀ σ, 0 ≤ X σ)
    (hW : TestBound W 1) (D : Set Site) :
    Integrable (fun σ => predictOld D (fun τ => X τ * W τ) σ ^ 2) vacuum ∧
    (∫ σ, predictOld D (fun τ => X τ * W τ) σ ^ 2 ∂vacuum) ≤
      ∫ σ, predictOld D X σ ^ 2 ∂vacuum := by
  have hxw := hX.mul (show IsBoundedObservable W from ⟨hW.1,1,hW.2⟩)
  have hi := predicted_square hxw D
  refine ⟨hi,integral_mono hi (predicted_square hX D) fun σ => ?_⟩
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  obtain ⟨K,hK⟩ := hX.2
  have ht : TestBound X K := ⟨hX.1,hK⟩
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((ht.mul hW).integrable (redraw D σ)).abs
      (ht.integrable (redraw D σ)) fun τ => ?_)
  rw [abs_mul,abs_of_nonneg (hp τ)]
  exact mul_le_of_le_one_right (hp τ) (hW.2 τ)

theorem upper_mirror (hX : IsBoundedObservable X) (hs : DependsOn X (upper q c)) :
    (∫ σ, predictOld (level q c) X σ ^ 2 ∂vacuum) =
      ∫ σ, X σ * X (reindex (mirror q c) σ) ∂vacuum := by
  let Y := fun σ => X (reindex (mirror q c) σ)
  have hl : DependsOn Y (lower q c) := by
    intro σ τ he
    apply hs
    intro x hx
    exact he (mirror q c x) (by
      change mirror q c x q ≤ c
      rw [Stiffness.Markov.mirror_apply]
      change c ≤ x q at hx
      omega)
  have hm : Measurable Y := hX.1.comp (reindex (mirror q c)).continuous.measurable
  have hy : MemLp Y 2 vacuum := (Detection.Mixing.bounded_square hX).comp_measurePreserving
    (Stiffness.Markov.mirror_preserving betaChi_pos Detection.Positive.Transfer.phase q c)
  have ht := Stiffness.Markov.integral_mirror_sq betaChi_pos Detection.Positive.Transfer.phase hy
    (CenterPlane.measurable_observed hm hl).stronglyMeasurable
  have he : given Detection.Positive.Transfer.law (level q c) Y =ᵐ[vacuum] predictOld (level q c) X :=
    (Stiffness.Markov.given_mirror betaChi_pos Detection.Positive.Transfer.phase (hX.integrable Detection.Positive.Transfer.law)).trans (predicted hX _)
  refine (integral_congr_ae (he.symm.mono fun _ hu => congrArg (· ^ 2) hu)).trans
    (ht.symm.trans (integral_congr_ae (.of_forall fun σ => ?_)))
  have hi := Stiffness.Markov.reindex_symm (mirror q c) σ
  rw [Stiffness.Markov.mirror_symm] at hi
  exact congrArg (fun τ => X τ * Y σ) hi

variable {ι : Type*} {l : Filter ι} {A : ι → Reading} {B : ℝ}

theorem upper_second
    (hA : ∀ᶠ i in l, IsBoundedObservable (A i) ∧ (∀ σ, 0 ≤ A i σ) ∧
      DependsOn (A i) (upper q c))
    (hB : ∀ᶠ i in l, (∫ σ, A i σ * A i (reindex (mirror q c) σ) ∂vacuum) ≤ B) :
    ∀ᶠ i in l, ∀ W : Reading, TestBound W 1 →
      Integrable (fun σ => predictOld (level q c) (fun τ => A i τ * W τ) σ ^ 2) vacuum ∧
      (∫ σ, predictOld (level q c) (fun τ => A i τ * W τ) σ ^ 2 ∂vacuum) ≤ B := by
  filter_upwards [hA,hB] with i hi hb W hw
  obtain ⟨ha,hc⟩ := tested_square hi.1 hi.2.1 hw (level q c)
  exact ⟨ha,hc.trans ((upper_mirror hi.1 hi.2.2).trans_le hb)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
