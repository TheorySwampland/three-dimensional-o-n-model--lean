module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plate.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Insert

/-! The compact Ward identity for a signed central insertion and
an arbitrary distant physical vector. The velocity is free to be
a conformal Killing field near each magnetic mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open QFTInfra.CFT
open scoped ContDiff

variable {y : Point 2} {V : Point 2 → Point 2} {χ : Point 2 → ℝ}
    {W : Point 2 → Tensor} {K : Set (Point 2)}


open Thermal.Exclusion.Delete.Exterior.Shell.Flow (shear work)
open Selection.Network.Eliminate.Origin.Cap.Flow (shear_continuous)
open Planar.Stress.WardFlux.Single (Killing)

variable {r : Fin n → ℝ} {η : Fin n → Mark}

theorem shear_support (V : Point 2 → Point 2) : tsupport (shear V) ⊆ tsupport V := by
  intro y hy
  by_contra he
  exact Flux.locally_flat (notMem_tsupport_iff_eventuallyEq.mp he) (Killing.constant 0) hy

theorem compact_shear (hc : HasCompactSupport V) : HasCompactSupport (shear V) :=
  hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (shear_support V)

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem shear_clear (hz : E.Clear t z) (h : Flux.Motion (2*E.b) E.Δ η z V r)
    (hs : ∀ y ∈ tsupport (shear V), 64*‖y‖ < t) :
    ∀ y ∈ tsupport (shear V), E.Clear t (Fin.cons y z) := by
  intro y hy
  refine ⟨hz.1,h.shear_safe hz.2.1 hy,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hs y hy
  | succ i => exact hz.2.2 i

theorem derivative_test (hz : E.Clear t z) (η : Fin n → Mark) :
    Continuous (fun x : H => fderiv ℝ (fun y => E.mixed t η y x) z) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (E.derivative_continuous hz η x).comp (x := x)
    (f := fun y => (z,y)) (continuous_const.prodMk continuous_id).continuousAt

theorem action_test (η : Fin n → Mark) (hw : Continuous W)
    (hc : HasCompactSupport W) (hs : ∀ y ∈ tsupport W, E.Clear t (Fin.cons y z)) :
    Continuous (fun x : H => E.action t η z x W) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (E.action_continuous η x hw hc hs).comp (x := x)
    (f := fun y => (z,y)) (continuous_const.prodMk continuous_id).continuousAt

theorem compact (hz : E.Clear t z) (h : Flux.Motion (2*E.b) E.Δ η z V r)
    (hc : HasCompactSupport V) (hs : ∀ y ∈ tsupport (shear V), 64*‖y‖ < t) (x : H) :
    E.action t η z x (shear V) =
      fderiv ℝ (fun y => E.mixed t η y x) z (V ∘ z) + (∑ i, r i) * E.mixed t η z x := by
  have hw : Continuous (shear V) := continuous_pi fun i => continuous_pi fun j =>
    shear_continuous h.smooth i j
  have he := E.shear_clear hz h hs
  refine (E.dense t).induction ?_ ?_ x
  · rintro x ⟨Λ,hx⟩
    have hm : (fun y => E.mixed t η y x) =ᶠ[𝓝 z] mean Λ E.Δ E.W η :=
      ((E.clear_open t _).eventually_mem hz).mono fun _ hy => hx.mixed hy η
    rw [hx.action η he,hm.fderiv_eq,hx.mixed hz]
    exact h.compact_view hz.2.1 hx.view hc
  · exact isClosed_eq (E.action_test η hw (compact_shear hc) he)
      (((E.derivative_test hz η).clm_apply continuous_const).add
        (continuous_const.mul (E.mixed t η z).continuous))

theorem response_symm (η : Fin n → Mark) (hz : E.Clear t (Fin.cons y z)) (x : H) :
    (E.response t η z x y).IsSymm := by
  ext i j
  change E.response t η z x y j i = E.response t η z x y i j
  refine (E.dense t).induction ?_ ?_ x
  · rintro x ⟨Λ,hx⟩
    rw [hx.response η hz]
    exact congrArg (fun T : Tensor => T i j) (hx.view.tensor_symmetric η hz.2.1)
  · exact isClosed_eq
      (E.mixed t (Fin.cons (.inr (j,i)) η) (Fin.cons y z)).continuous
      (E.mixed t (Fin.cons (.inr (i,j)) η) (Fin.cons y z)).continuous

theorem response_trace (η : Fin n → Mark) (hz : E.Clear t (Fin.cons y z)) (x : H) :
    (E.response t η z x y).trace = 0 := by
  refine (E.dense t).induction ?_ ?_ x
  · rintro x ⟨Λ,hx⟩
    rw [hx.response η hz]
    exact hx.view.tensor_trace η hz.2.1
  · refine isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun i _ =>
      (E.mixed t (Fin.cons (.inr (i,i)) η) (Fin.cons y z)).continuous

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
