module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Curve.Differentiate
import Mathlib.Tactic.FunProp

/-! The integrated slope is the derivative of a marked time. Joint translation of the times can be absorbed by the stress position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.WardFlux.Single (Fields)
open Selection.Network.Eliminate.Origin.Cap
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {n m : ℕ} {Q : FieldLaw 2} {L : Fin n → Letter}
    {d : Fin n → ℝ} {i : Fin n} {s q : ℝ} {y : Fin n → Plane}
    {G : ScalarStressKernel 2 (Fin 2)}

open Planar.Stress.Insertion.Radial.Mirror (active_fields active_primary)
open Planar.Stress (Tensor magneticExtension_spin)
open ScalarStressKernel (transform)

def vary (d : Fin n → ℝ) (i : Fin n) (s : ℝ) : Fin n → ℝ :=
  d + s • Pi.single i 1

theorem stamp_vary (d : Fin n → ℝ) (i : Fin n) (y : Fin n → Plane) (s : ℝ) :
    stamp (vary d i s) y = stamp d y + s • (Pi.single i (QFTInfra.CFT.axis (d := 2) 0) : Config 2 n) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [stamp,vary,place,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,
      mul_one,add_smul,QFTInfra.CFT.axis,Critical.Rotation.axis,add_right_comm]
  simp [stamp,vary,Pi.single_eq_of_ne h]

private theorem smooth_stamp (d : Fin n → ℝ) : ContDiff ℝ 1 (stamp d) := by
  unfold stamp place
  fun_prop

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)

theorem scalar : Traction.Scalar (normalizedKernel g.Q) X.Δ :=
  Traction.scalar_of_conformal X.system.geometry.conformal
    fun m l z _ => congrFun (magneticExtension_spin _ m l) z

theorem fields : Fields (Element.G X) :=
  active_fields X.system.geometry.conformal X.system.geometry.bounded X.stress.covariant

include X

theorem moment_shift (L : Fin n → Letter) (hd : Function.Injective d) (c : ℝ) :
    moment g.Q L (fun i => d i + c) = moment g.Q L d := by
  simp only [moment,stamp_shift,(scalar X).shift _ (stamp_injective hd _)]

theorem sheet_shift (L : Fin n → Letter) (hd : Function.Injective d)
    (hs : ∀ i, d i ≠ s) (c : ℝ) (z : ℂ) :
    sheet (Element.G X) g.Q L (fun i => d i + c) (s+c) z =
      sheet (Element.G X) g.Q L d s z := by
  have hp : (Element.G X).IsPrimary (fun _ => X.Δ) :=
    active_primary X.system.geometry.conformal X.system.geometry.bounded
      X.stress.covariant X.stress.neutral
  let l : Fin (n+1) → Fin 2 ⊕ Tensor :=
    Fin.cons (.inr (Matrix.single 0 0 1)) (.inl ∘ color L)
  have hT : transform (1 : Tensor) ∘ l = l := by
    funext j
    cases j using Fin.cases <;> simp [l,transform]
  refine integral_congr_ae (.of_forall fun y => congrArg (weight g.Q L y * ·) ?_)
  have he := (hp _ l _ (stamp_apart hd hs y z)).1 1 (c • QFTInfra.CFT.axis 0) 1
    (by simp) one_pos
  rw [hT,Real.one_rpow,one_mul] at he
  have hY : (fun j => (1:ℝ) • (1:Tensor).mulVec
      ((Fin.cons (atTime s z) (stamp d y) : Config 2 (n+1)) j) + c • QFTInfra.CFT.axis 0) =
      Fin.cons (atTime (s+c) z) (stamp (fun i => d i + c) y) := by
    funext j
    cases j using Fin.cases <;> simp [atTime_shift,stamp_shift]
  rw [hY] at he
  exact he

theorem moment_deriv (L : Fin n → Letter) (hd : Function.Injective d) (i : Fin n) :
    HasDerivAt (fun s => moment g.Q L (vary d i s)) (slope g.Q L d i) 0 := by
  let v : Config 2 n := Pi.single i (QFTInfra.CFT.axis 0)
  let Y (p : ℝ × (Fin n → Plane)) := stamp d p.2 + p.1 • v
  have hY : ContDiff ℝ 1 Y :=
    ((smooth_stamp d).comp contDiff_snd).add (contDiff_fst.smul contDiff_const)
  let K := normalizedKernel g.Q n (color L)
  have hs (y : Fin n → Plane) : ContDiffAt ℝ 1 K (Y (0,y)) := by
    simp only [Y,zero_smul,add_zero]
    exact ((scalar X).smooth (color L) (stamp_injective hd y)).of_le (by simp)
  simp only [moment,slope,stamp_vary]
  refine Traction.Curve.weighted_derivative (f := K ∘ Y)
    (v := fun y => fderiv ℝ K (stamp d y) v) (weight_continuous g.Q L)
    (weight_compact _ _) (fun y _ => (hs y).comp _ hY.contDiffAt) (fun y _ => ?_)
  have ha : HasDerivAt (fun t : ℝ => Y (t,y)) v 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (stamp d y)).congr_deriv (one_smul _ _)
  have he := ((hs y).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 ha
  simp only [Y,zero_smul,add_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
