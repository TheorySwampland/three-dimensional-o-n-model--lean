module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure
import UniqueCFT.Entropy.Kosaki.ComplexVector

/-! The real conditional means on a mirror plane and their complex L² vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Filter MeasureTheory NonGaussian StatisticalMechanics CenterPlane Stress.Fixed
open Stiffness.Markov (level lower given reindex)
open Equator.Loop.Time.Light.Plane (Whole)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_inner complexVector_mem)
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {h r s : ℕ}

private theorem bounded_memLp {X : Observable} (hX : IsBoundedObservable X) :
    MemLp X 2 ν.toMeasure := by
  obtain ⟨C, hC⟩ := hX.2
  exact MemLp.of_bound hX.1.aestronglyMeasurable C
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC σ))

/-- Pairing equality for all exterior tests gives equality of the actual
axis-two conditional means on every plane beyond the exterior cut. -/
theorem axis_prediction_eq {X Y : Observable} (hs : s < h)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (he : ∀ H : Observable, IsBoundedObservable H → DependsOn H (box s : Set Site)ᶜ →
      (∫ σ, X σ * H σ ∂ν.toMeasure) = ∫ σ, Y σ * H σ ∂ν.toMeasure) :
    given ν (level 2 (h : ℤ)) X =ᵐ[ν.toMeasure] given ν (level 2 (h : ℤ)) Y := by
  have hsub : level 2 (h : ℤ) ⊆ (box s : Set Site)ᶜ := by
    intro x hx hx'
    have hxs := ((PhaseDiagram.Pressure.box_mem_iff _ _).mp hx' 2).2
    change x 2 = (h : ℤ) at hx
    rw [hx] at hxs
    exact (Int.ofNat_lt.mpr hs).not_ge hxs
  refine condExp_eq_of_tests (hX.integrable ν) integrable_condExp
    stronglyMeasurable_condExp.measurable fun H hH => ?_
  have hb : IsBoundedObservable (⇑H) := .of_continuous H.continuous
  exact (he H hb (hH.mono hsub)).trans
    (Stiffness.Markov.integral_mul_condExp (hY.integrable ν)
      (Stiffness.Markov.stronglyMeasurable_of_dependsOn hH) ((hY.mul hb).integrable ν))

private theorem mirror_mean {X : Observable} (hν : IsFreeBoundaryState betaChi ν)
    (hr : r ≤ h) (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site)) :
    Shell.mirror ν X h = Real.sqrt (∫ σ, given ν (level 2 (h : ℤ)) X σ ^ 2 ∂ν.toMeasure) := by
  have hm : StronglyMeasurable[observed 2 (lower 2 (h : ℤ))] X :=
    (measurable_observed hX.1 (hx.mono fun _ hz =>
      ((PhaseDiagram.Pressure.box_mem_iff _ _).mp hz 2).2.trans (Int.ofNat_le.mpr hr))).stronglyMeasurable
  rw [Shell.mirror]
  apply congrArg Real.sqrt
  refine (integral_congr_ae (.of_forall fun σ => mul_comm _ _)).trans ?_
  exact Stiffness.Markov.integral_mirror_sq NonGaussian.Threshold.betaChi_pos
    (Recovery.Plane.phase hν) (bounded_memLp hX) hm

/-- A measure-preserving change of lattice coordinates carries the mirror
prediction to the plane Hilbert space without changing its norm. -/
theorem vector {X : Observable} (hν : IsFreeBoundaryState betaChi ν)
    (hr : r ≤ h) (hX : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (e : Equiv.Perm Site) (hp : MeasurePreserving (reindex (N := 2) e) ν.toMeasure ν.toMeasure)
    (he : ∀ x, e x ∈ level 0 0 ↔ x ∈ level 2 (h : ℤ)) :
    ∃ v : Whole ν, ‖v‖ = Shell.mirror ν X h ∧
      ⇑v.val =ᵐ[ν.toMeasure] fun σ => (ν.toMeasure[X ∘ reindex e | Recovery.Plane.face] σ : ℂ) := by
  have hmem : MemLp (X ∘ reindex e) 2 ν.toMeasure := (bounded_memLp hX).comp_measurePreserving hp
  let u := condExpL2 ℝ ℝ Recovery.Plane.face_le (hmem.toLp _)
  let v : Whole ν := ⟨complexVector u.val, complexVector_mem u.property⟩
  have hu : ⇑u.val =ᵐ[ν.toMeasure] ν.toMeasure[X ∘ reindex e | Recovery.Plane.face] :=
    hmem.condExpL2_ae_eq_condExp (𝕜 := ℝ) Recovery.Plane.face_le
  refine ⟨v, ?_, (Complex.ofRealCLM.coeFn_compLp' _).trans
    (hu.mono fun σ hh => congrArg Complex.ofReal hh)⟩
  have hv : ‖v‖ = ‖u.val‖ := by
    change ‖complexVector u.val‖ = ‖u.val‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), complexVector_inner, real_inner_self_eq_norm_sq]
    exact Real.sqrt_sq (norm_nonneg _)
  have ht := Stiffness.Markov.condExp_reindex e hp he (hX.integrable ν)
  have hm : MeasurableEmbedding (reindex (N := 2) e) :=
    (reindex e).continuous.measurableEmbedding
      (Function.LeftInverse.injective (Stiffness.Markov.reindex_symm e))
  rw [hv, mirror_mean hν hr hX hx, ← Real.sqrt_sq (norm_nonneg u.val)]
  apply congrArg Real.sqrt
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, ← sq]
  rw [← hp.integral_comp hm (fun σ => given ν (level 2 (h : ℤ)) X σ ^ 2)]
  exact integral_congr_ae ((hu.trans ht).mono fun σ hσ => congrArg (· ^ 2) hσ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
