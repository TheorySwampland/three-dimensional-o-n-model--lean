module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Force
import Mathlib.Tactic.Ring

/-! The word law at separate points gives the charges of constant velocities.
A constant velocity cut off near one mark is a stream up to a field which
vanishes near all marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.CFT
open QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Visible.Spin (Family)
open Stress.Insertion.Radial.Mirror (active)
open Stress.WardFlux
open Stress.WardFlux.Single
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Reheat.Axis.Scalar.Motion (zone force)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {y : Config 2 n} {i : Fin n} {g : Point 2 → ℝ}

/-- The potential of a constant velocity below a cutoff. -/
def cutoff (h : Captures g y i) (e : Point 2) : Potential := fun j k =>
  HasCompactSupport.toSchwartzMap (f := fun x => g x * (1/2 * e j * x k)) h.compact.mul_right
    (h.smooth.mul (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff))

theorem cutoff_compact (h : Captures g y i) (e : Point 2) (j k : Fin 3) :
    HasCompactSupport ⇑(cutoff h e j k) :=
  HasCompactSupport.mul_right (f := g) (f' := fun x => 1/2 * e j * x k) h.compact

/-- The stream is constant near every mark. -/
theorem cutoff_flat (h : Captures g y i) (e : Point 2) (b : Fin n) (j : Fin 3) :
    current (cutoff h e) j =ᶠ[𝓝 (y b)] fun _ => (if b = i then 1 else 0) * e j := by
  filter_upwards [(h.local_eq b).eventually_nhds] with p hp
  let c : ℝ := if b = i then 1 else 0
  have hd (j k m : Fin 3) : fderiv ℝ (cutoff h e j k) p (Pi.single m 1) =
      c * (1/2 * e j * if k = m then 1 else 0) := by
    have he : ⇑(cutoff h e j k) =ᶠ[𝓝 p] fun x => c * (1/2 * e j * x k) :=
      hp.mono fun x hx => show g x * (1/2 * e j * x k) = _ from congrArg (· * (1/2 * e j * x k)) hx
    have hf : HasFDerivAt (fun x : Point 2 => c * (1/2 * e j * x k))
        (c • ((1/2 * e j) • (ContinuousLinearMap.proj k : Point 2 →L[ℝ] ℝ))) p :=
      ((hasFDerivAt_apply (𝕜 := ℝ) k p).const_mul _).const_mul _
    rw [he.fderiv_eq,hf.fderiv]
    simp [Pi.single_apply]
  change velocity (cutoff h e) j p = _
  rw [velocity_apply]
  simp only [hd]
  change (∑ k : Fin 3, _) = c * e j
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

private theorem flat_integrable {G : ScalarStressKernel 2 (Fin 2)} (hg : Fields G) (l : Fin n → Fin 2)
    (hy : Function.Injective y) {w : Point 2 → ℝ} {c : Fin n → ℝ} (hs : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (he : ∀ b, w =ᶠ[𝓝 (y b)] fun _ => c b) {V : Point 2 → Point 2}
    (hV : ContDiff ℝ ∞ V) (a : Fin 3) :
    Integrable fun z => Stress.WardFlux.Single.current G l y V a z * fderiv ℝ w z (axis a) := by
  refine Stress.Fixed.Construction.Response.integrable_weight
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (axis a)) fun z hz => ?_
  refine (hg.current_smooth l (Fin.cons_injective_iff.mpr ⟨?_,hy⟩) hV a).continuousAt
  rintro ⟨b,rfl⟩
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hz
  filter_upwards [(he b).eventually_nhds] with p hp
  rw [Filter.EventuallyEq.fderiv_eq hp,fderiv_const_apply]
  rfl

/-- The word law moves an isolated mark. -/
theorem moved_of_pointed {T : Family (space Q Δ)}
    (hg : Fields (active (magneticExtension (normalizedKernel Q)) Δ T)) (h : Pointed Q Δ T) :
    Moved (active (magneticExtension (normalizedKernel Q)) Δ T) (normalizedKernel Q) := by
  intro n l y i g hy hc a
  let G := active (magneticExtension (normalizedKernel Q)) Δ T
  let P := cutoff hc (axis a)
  let w (j : Fin 3) : Point 2 → ℝ := current P j
  have hP := cutoff_compact hc (axis a)
  have hv := current_solenoidal hP
  have hflat (j : Fin 3) (b : Fin n) := cutoff_flat hc (axis a) b j
  have hz : y ∈ zone (current P) (Pi.single i (axis a)) := by
    refine ⟨hy,fun b j => (hflat j b).trans (.of_forall fun _ => ?_)⟩
    by_cases hb : b = i
    · subst hb
      simp
    simp [hb]
  rw [← h l hP hz]
  obtain ⟨k,hk⟩ := (apart_at hy).exists
  have h₁ (j : Fin 3) : localCharge G l y (fun _ => axis j) (w j) =
      (axis a : Point 2) j * localCharge G l y (fun _ => axis j) g := by
    rw [hg.bundle l hy contDiff_const (Killing.constant _) (hv.smooth j) (hv.compact j) (hflat j) (apart_bell hk),
      hg.compare l hy contDiff_const (Killing.constant _) hc (apart_bell hk i)]
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h₂ : force (table Q Δ T) l (current P) y = ∑ j, localCharge G l y (fun _ => axis j) (w j) := by
    have hi (j c : Fin 3) := flat_integrable hg l hy (hv.smooth j) (hv.compact j) (hflat j)
      (V := fun _ => axis j) contDiff_const c
    rw [show (∑ j, localCharge G l y (fun _ => axis j) (w j)) = _ from
      (integral_finsetSum _ fun j _ => integrable_finsetSum _ fun c _ => hi j c).symm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_)
    refine congrArg (· * _) ?_
    have he (b : Fin 3) : entry (active (magneticExtension (normalizedKernel Q)) Δ T) l y c b x = table Q Δ T n l y c b x :=
      Stress.Insertion.Radial.Mirror.active_entry T l y c b x
    simp only [Stress.WardFlux.Single.current,he,axis,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  rw [h₂,Finset.sum_congr rfl fun j _ => h₁ j]
  have h₃ (C : Fin 3 → ℝ) : (∑ j, (axis a : Point 2) j * C j) = C a := by simp [axis,Pi.single_apply]
  exact (h₃ fun j => localCharge G l y (fun _ => axis j) g).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
