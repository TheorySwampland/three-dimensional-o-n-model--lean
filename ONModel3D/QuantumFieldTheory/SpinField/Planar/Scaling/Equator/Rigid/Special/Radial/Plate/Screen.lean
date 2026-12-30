module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plate.Derivation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A screen isolates one mark inside the region visible from the
intermediate plane. Its slope is the tensor weight of the corresponding
local charge. -/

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
    (E : Experiment u P H) {n : ℕ} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Planar.Stress (Tensor)
open Planar.Stress.Fixed (contraction)
open QFTInfra.CFT
open scoped ContDiff

variable {y : Point 2} {V : Point 2 → Point 2} {χ : Point 2 → ℝ}
    {W : Point 2 → Tensor} {K : Set (Point 2)}


open Flux (Screen pivot_free pivot_slope charge density)

def weight (χ : Point 2 → ℝ) (V : Point 2 → Point 2) (y : Point 2) : Tensor :=
  Matrix.of fun i j => fderiv ℝ χ y (QFTInfra.CFT.axis i) * V y j

theorem weight_continuous (hχ : ContDiff ℝ ∞ χ) (hV : Continuous V) :
    Continuous (weight χ V) :=
  continuous_pi fun i => continuous_pi fun j =>
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((continuous_apply j).comp hV)

theorem weight_support (χ : Point 2 → ℝ) (V : Point 2 → Point 2) :
    tsupport (weight χ V) ⊆ tsupport (fderiv ℝ χ) := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  refine subset_tsupport _ (show fderiv ℝ χ y ≠ 0 from fun h => ?_)
  apply hy
  ext i j
  simp [weight,h]

theorem weight_compact (hχ : HasCompactSupport χ) (V : Point 2 → Point 2) :
    HasCompactSupport (weight χ V) :=
  (hχ.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (weight_support _ _)

theorem charge_eq (H : Point 2 → Tensor) (V : Point 2 → Point 2) (χ : Point 2 → ℝ) :
    (∫ y, contraction (H y) (weight χ V y)) = charge H V χ := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

variable {z : Config 2 (n+1)} {i : Fin (n+1)}

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem narrow_screen (hz : E.Clear t z) (i : Fin (n+1)) :
    ∃ χ, Screen (2*E.b) (z i) (z ∘ i.succAbove) χ ∧
      ∀ y ∈ tsupport χ, 64*‖y‖ < t := by
  let D := {y | Free₀ (2*E.b) (Fin.cons y (z ∘ i.succAbove)) ∧ 64*‖y‖ < t}
  have ho : IsOpen D := ((free_open (2*E.b) _).preimage
    (cons_continuous continuous_id continuous_const)).inter
      (isOpen_lt (continuous_const.mul continuous_norm) continuous_const)
  have hm : z i ∈ D := ⟨pivot_free i hz.2.1,hz.2.2 i⟩
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hm)
  let χ : ContDiffBump (z i) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hs : tsupport ⇑χ ⊆ D := by rw [χ.tsupport_eq]; exact h
  exact ⟨χ,⟨χ.contDiff,χ.hasCompactSupport,fun _ hy => (hs hy).1,χ.eventuallyEq_one⟩,
    fun _ hy => (hs hy).2⟩

omit [CompleteSpace P.E] [CompleteSpace H] in
theorem slope_clear (hz : E.Clear t z)
    (h : Screen (2*E.b) (z i) (z ∘ i.succAbove) χ)
    (hs : ∀ y ∈ tsupport χ, 64*‖y‖ < t) (V : Point 2 → Point 2) :
    ∀ y ∈ tsupport (weight χ V), E.Clear t (Fin.cons y z) := by
  intro y hy
  have hm := weight_support χ V hy
  refine ⟨hz.1,pivot_slope h hz.2.1 hm,?_⟩
  intro k
  cases k using Fin.cases with
  | zero => exact hs y (tsupport_fderiv_subset ℝ hm)
  | succ j => exact hz.2.2 j

variable {E} in
theorem Witness.pivot (h : E.Witness t x Λ) (hz : E.Clear t z)
    (hχ : Screen (2*E.b) (z i) (z ∘ i.succAbove) χ)
    (hs : ∀ y ∈ tsupport χ, 64*‖y‖ < t) (η : Fin (n+1) → Mark) (j : Fin 3) :
    HasDerivAt (fun r : ℝ => E.mixed t η (z + r • (Pi.single i (QFTInfra.CFT.axis j) : Config 2 (n+1))) x)
      (E.action t η z x (weight χ (fun _ => QFTInfra.CFT.axis j))) 0 := by
  rw [h.action _ (E.slope_clear hz hχ hs _),charge_eq]
  refine (Flux.pivot_derivative_view h.view η hz.2.1 j hχ).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun r : ℝ => z + r • (Pi.single i (QFTInfra.CFT.axis j) : Config 2 (n+1))) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun r : ℝ => z + r • (Pi.single i (QFTInfra.CFT.axis j) : Config 2 (n+1))) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using hc.tendsto 0
  exact (ht.eventually ((E.clear_open t _).eventually_mem hz)).mono fun _ hu => h.mixed hu η

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
