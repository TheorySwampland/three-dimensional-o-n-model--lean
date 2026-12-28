module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Axis
public import UniqueCFT.Conformal.Tube.Wick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! Identify the Wick slice and its time Ward residual for a fixed ordered
component word. Both kernels are tested against the same compact tensors
in the chamber of strictly increasing positive times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling.FirstZero.Ball Filter Metric MeasureTheory
open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WickRotationReconstruction
open Critical.Rotation (productTest productTest_support probes probes_bump radius_tendsto)
open UniqueCFT.Tube (ordered_open ordered_injective ordered_nonempty wickLinear residual)
open scoped Topology

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin N} {F : ComplexConfig 2 n → ℂ}

/-- Pointwise identification uses only Wick pairing on flat tests and
the chosen separated density of the same joint distributions. -/
theorem ordered_slice (hk : RepresentsSeparated M K)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hw : ∀ t : ZeroTest 2 n, M n l t.val = ∫ y, F (wickRotate y) * t.val y) :
    Set.EqOn (fun y => F (wickRotate y)) (fun y => (K n l y : ℂ))
      (orderedPositiveTimeRegion 2 n) := by
  intro x hx
  have hc : ContinuousOn (fun y => F (wickRotate y)) (orderedPositiveTimeRegion 2 n) :=
    hF.continuousOn.comp (wickLinear n).continuous.continuousOn
      fun _ hy => IsingI.wickRotate_mem_forwardTube hy
  have hk' := Complex.continuous_ofReal.comp_continuousOn (hk n l).1.continuousOn
  have ha := product_limit_open (ordered_open n) hc hx radius_tendsto (probes_bump x)
  have hb := product_limit hk' (ordered_injective hx) radius_tendsto (probes_bump x)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp ((ordered_open n).mem_nhds hx)
  refine tendsto_nhds_unique_of_eventuallyEq ha hb ?_
  filter_upwards [radius_tendsto.eventually_le_const hr] with j hj
  let t := productTest (probes x j)
  have hs : tsupport ⇑t ⊆ closedBall x r :=
    productTest_support hr.le fun i => (probes_bump x j i).mono hj
  have ht : HasCompactSupport ⇑t :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hs
  have hu := hs.trans hball
  have hd : Disjoint (tsupport ⇑t) (coincidenceLocus 2 n) := by
    apply Set.disjoint_left.mpr
    rintro y hy ⟨i, k, hik, he⟩
    exact hik (ordered_injective (hu hy) he)
  exact (hw ⟨t, IsingI.vanishesOnDiagonal_of_ordered hu⟩).symm.trans ((hk n l).2 t ht hd).2

/-- The Wick rotation of the real-time generator is i/2 times the Euclidean
generator in the time direction. The identity is valid for mixed words. -/
theorem ordered_residual (hk : RepresentsSeparated M K)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hw : ∀ t : ZeroTest 2 n, M n l t.val = ∫ y, F (wickRotate y) * t.val y)
    (Δ : ℝ) {x : Config 2 n} (hx : x ∈ orderedPositiveTimeRegion 2 n) :
    residual Δ F (wickRotate x) =
      (Complex.I / 2) * (UniqueCFT.timeWardOperator Δ (K n l) x : ℂ) := by
  let L := fun m => K m (Rotation.throughWord l m)
  have he : L n = K n l := congrArg (K n) (Rotation.throughWord_self l)
  have hs := (hk n l).1
  have h := ordered_slice hk hF hw
  rw [← he] at hs h ⊢
  exact UniqueCFT.Tube.wick_residual (K := L) Δ hF hs h hx

/-- A vanishing tube residual gives a germ without assuming any
symmetry of the order of the insertions. -/
theorem germ_of_tube (hk : RepresentsSeparated M K)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hw : ∀ t : ZeroTest 2 n, M n l t.val = ∫ y, F (wickRotate y) * t.val y)
    (hz : ∀ z ∈ forwardTube 2 n, residual Δ F z = 0) : Germ Δ (K n l) := by
  obtain ⟨x, hx⟩ := ordered_nonempty n
  refine ⟨x, ordered_injective hx, ?_⟩
  filter_upwards [(ordered_open n).mem_nhds hx] with y hy
  have he := hz _ (IsingI.wickRotate_mem_forwardTube hy)
  rw [ordered_residual hk hF hw Δ hy] at he
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (div_ne_zero Complex.I_ne_zero (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
