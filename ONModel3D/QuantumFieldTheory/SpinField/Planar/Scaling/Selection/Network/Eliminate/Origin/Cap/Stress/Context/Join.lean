module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Ward
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-! A simultaneous displacement of several fields. Only the values of the
cutoff in neighbourhoods of the fields enter the derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {s : System Q Δ}
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)} {n : ℕ}

/-- The charge of a translation, with arbitrary weights on the fields. -/
theorem Stress.translation_charge (h : Stress s T) (l : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) {g : Point 2 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    {c : Fin n → ℝ} (hf : ∀ k, g =ᶠ[𝓝 (x k)] fun _ => c k) (j : Fin 3) :
    (∫ y, ∑ i, fderiv ℝ g y (axis i) *
      evaluate (magneticExtension (normalizedKernel Q)) Δ l y x (T i j).val) =
      fderiv ℝ (normalizedKernel Q n l) x (fun k => c k • axis j) := by
  refine Eq.trans ?_ ((h.charges l hx contDiff_const (Killing.constant (axis j)) hg hc hf).trans ?_)
  · refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_comm]
    simp [Planar.Stress.WardFlux.Single.current,active_entry,axis,Pi.single_apply,mul_ite,values]
  · have he (k : Fin n) : localAction Δ (normalizedKernel Q n l) x (fun _ => axis j) k =
        fderiv ℝ (normalizedKernel Q n l) x (Pi.single k (axis j)) := by simp [localAction,jac]
    simp only [he,← smul_eq_mul,← map_smul,← map_sum]
    congr 1
    funext i
    simp [Finset.sum_apply,Pi.single_apply]

/-- The outer word stays still and the fields near the base move together. -/
def mask (w : Word) (n : ℕ) : Fin (w.length+n) → ℝ := Fin.append (fun _ => 0) (fun _ => 1)

theorem mask_flat (w : Word) {z : Config 2 n} (hs : ∀ k, ‖z k‖ < small) {v : Point 2}
    (hv : dist v base ≤ reach) (k : Fin (w.length+n)) :
    ⇑collar =ᶠ[𝓝 (join w z v k)] fun _ => mask w n k := by
  cases k using Fin.addCases with
  | left i =>
    simp only [mask,join,Fin.append_left,Function.comp_apply]
    exact collar_outside (lt_of_not_ge fun h => (outer_far w i).not_gt (near_radius h))
  | right i =>
    simp only [mask,join,Fin.append_right]
    exact collar_inside (mark_near (hs i) hv)

theorem join_continuous (w : Word) (z : Config 2 n) : Continuous (join w z) := by
  refine continuous_pi fun k => ?_
  cases k using Fin.addCases <;> simp only [join,Fin.append_left,Fin.append_right]
  · exact continuous_const
  · exact continuous_const.add continuous_id

theorem join_deriv (w : Word) (z : Config 2 n) (v : Point 2) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => join w z (v + t • axis j)) (fun k => mask w n k • axis j) 0 := by
  refine hasDerivAt_pi.mpr fun k => ?_
  cases k using Fin.addCases with
  | left i =>
    simp only [mask,join,Fin.append_left,zero_smul]
    exact hasDerivAt_const _ _
  | right i =>
    simp only [mask,join,Fin.append_right,one_smul]
    simpa using ((((hasDerivAt_id' (0:ℝ)).smul_const (axis j : Point 2)).const_add v).const_add (z i))

/-- The shell integral is the derivative of the joined word. -/
theorem Stress.join_derivative (h : Stress s T) (w : Word) (l : Fin (w.length+n) → Fin 2)
    {z : Config 2 n} (hz : Function.Injective z) (hs : ∀ k, ‖z k‖ < small)
    {v : Point 2} (hv : dist v base ≤ reach) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => normalizedKernel Q _ l (join w z (v + t • axis j)))
      (∫ y in shell, ∑ i, fderiv ℝ collar y (axis i) *
        evaluate (magneticExtension (normalizedKernel Q)) Δ l y (join w z v) (T i j).val) 0 := by
  have hi := join_injective w hz hs hv
  have hK := scalar_of_conformal s.geometry.conformal fun m l z _ => congrFun (magneticExtension_spin _ m l) z
  have hd : HasFDerivAt (normalizedKernel Q _ l) (fderiv ℝ (normalizedKernel Q _ l) (join w z v))
      (join w z (v + (0:ℝ) • axis j)) := by
    rw [zero_smul,add_zero]
    exact ((hK.smooth l hi).differentiableAt (by simp)).hasFDerivAt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [collar_gradient hy]),
    h.translation_charge l hi collar.contDiff collar.hasCompactSupport (mask_flat w hs hv)]
  exact hd.comp_hasDerivAt 0 (join_deriv w z v j)

theorem place_monic (v : Point 2) (l : Fin n → Fin 2) (z : Config 2 n) :
    place v (monic l z) = monic l (fun k => z k + v) := by
  rw [place,push_monic,Finset.prod_const_one,one_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
