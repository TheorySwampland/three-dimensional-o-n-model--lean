module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import UniqueCFT.Conformal.Flow

/-! Shrinking real windows recover the pointwise Ward residual.
All tests in the limiting argument can be chosen nonnegative before
varying a single factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Critical.Interaction Scaling.FirstZero.Ball Scaling.Collision Filter
open Metric QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open UniqueCFT (timeWardOperator timeWardVariation)
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {U : Set (Config 2 n)} {x : Config 2 n}

/-- Read the residual by varying independent probability windows. The
derivatives of the windows need no uniform bound as their radii shrink. -/
theorem sum_limit (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (l : Fin n → Fin 2) (hx : Function.Injective x)
    {F G : ℕ → Fin n → RealTest} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ j i, IsUnitBumpAt (F j i) (x i) (r j))
    (hg : ∀ j i y, G j i y = timeWardVariation Δ (F j i) y) :
    Tendsto (fun j => ∑ i, RealWord μ l (Function.update (F j) i (G j i))) atTop
      (𝓝 (timeWardOperator Δ (K n l) x)) := by
  have hc : ContinuousOn (timeWardOperator Δ (K n l)) {y | Function.Injective y} :=
    fun _ hy => (UniqueCFT.continuousAt_timeWardOperator
      ((hk n l).1.of_le (by simp)) Δ hy).continuousWithinAt
  refine (integrate_limit hc hx hr hb).congr' ?_
  filter_upwards [eventually_separate hx hr hb] with j hd
  exact (sum_eq hm hk l (fun i => (hb j i).hasCompactSupport) hd (hg j)).symm

theorem TestedOn.pointwise (ht : TestedOn μ Δ l U)
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K)
    (hx : Function.Injective x) (hu : U ∈ 𝓝 x) : timeWardOperator Δ (K n l) x = 0 := by
  let F := fun j i => Split.bump (x i) j
  have hb (j i) : IsUnitBumpAt (F j i) (x i) (Rotation.radius j) := Split.bump_at _ _
  have hf (j i) := (hb j i).hasCompactSupport
  choose G hg using fun j i => UniqueCFT.exists_timeWardVariation Δ (F j i) (hf j i)
  have hlim := sum_limit hm hk l hx Rotation.radius_tendsto hb hg
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
  filter_upwards [eventually_separate hx Rotation.radius_tendsto hb,
    Rotation.radius_tendsto.eventually_le_const hr] with j hd hj
  refine ht (F j) (hf j) hd ?_ (G j) (hg j)
  intro y hy
  apply hsub
  refine (dist_pi_le_iff hr.le).mpr fun i => ?_
  exact mem_closedBall.mp (closure_minimal ((hb j i).mono hj).support
    isClosed_closedBall (hy i))

/-- A moment identity on a single neighborhood implies a pointwise Ward germ. -/
theorem Tested.germ (ht : Tested μ Δ l)
    (hm : RepresentsMoments μ M) (hk : RepresentsSeparated M K) : Germ Δ (K n l) := by
  obtain ⟨x, U, hx, hu, hw⟩ := ht
  refine ⟨x, hx, ?_⟩
  filter_upwards [(UniqueCFT.isOpen_distinct_config n).mem_nhds hx, eventually_eventually_nhds.mpr hu]
    with y hy hU
  exact hw.pointwise hm hk hy hU

theorem tested_iff_germ (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (l : Fin n → Fin 2) :
    Tested μ Δ l ↔ Germ Δ (K n l) := by
  refine ⟨fun ht => ht.germ hm hk, ?_⟩
  rintro ⟨x, hx, hg⟩
  exact ⟨x, {y | timeWardOperator Δ (K n l) y = 0}, hx, hg,
    testedOn_of_zero hm hk l (fun _ hy _ => hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
