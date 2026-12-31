module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
import Mathlib.Tactic.Ring

/-! Charges are linear in the velocity and independent of a cutoff change invisible to the insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Metric
open Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
local notation "eAxis" => QFTInfra.CFT.axis (d := 2)
local notation "axialJet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

theorem cons_diff (z : Config 2 m) :
    Differentiable ℝ (fun x : Point 2 => (Fin.cons x z : Config 2 (m+1))) := by
  refine differentiable_pi.mpr fun i => ?_
  cases i using Fin.cases with
  | zero => exact differentiable_id
  | succ i =>
    simp only [Fin.cons_succ]
    exact differentiable_const _

theorem field_continuous (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol)
    {z : Config 2 m} {y : Point 2} (hz : Function.Injective (Fin.cons y z)) :
    ContinuousAt (field K hx v z) y := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  exact ((reads K hx v i j).analytic hz).continuousAt.tendsto.comp
    ((cons_diff z).continuous.tendsto y)

variable {z : Config 2 m} {χ ψ : Point 2 → ℝ} {V W : Point 2 → Point 2}
    (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol)
    (hz : Function.Injective (Fin.cons 0 z))

include hz

theorem Window.integrable (h : Window z χ) (hV : Continuous V) :
    Integrable (density (field K hx (Fin.cons none v) (Fin.cons 0 z)) V χ) := by
  refine (density_continuous h.smooth hV fun _ hy =>
    field_continuous K hx _ (h.slope hz hy)).integrable_of_hasCompactSupport ?_
  exact (h.compact.fderiv ℝ).isCompact.of_isClosed_subset
    (isClosed_tsupport _) (density_support _ _ _)

theorem Window.add (h : Window z χ) (hV : Continuous V) (hW : Continuous W) :
    charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) (V+W) χ =
      charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) V χ +
      charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) W χ := by
  rw [charge,charge,charge,← integral_add (h.integrable K hx v hz hV) (h.integrable K hx v hz hW)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [density,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem Window.sub (h : Window z χ) (h' : Window z ψ) (hV : Continuous V) :
    charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) V (χ-ψ) =
      charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) V χ -
      charge (field K hx (Fin.cons none v) (Fin.cons 0 z)) V ψ := by
  rw [charge,charge,charge,← integral_sub (h.integrable K hx v hz hV)
    (h'.integrable K hx v hz hV)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : fderiv ℝ (χ-ψ) x = fderiv ℝ χ x - fderiv ℝ ψ x :=
    ((h.smooth.differentiable (by simp) x).hasFDerivAt.sub
      (h'.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [density,he,_root_.sub_apply,sub_mul,Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
end

/-! Relabel the coordinate axes in the localized work integral, transporting the cutoff along with the axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Metric
open Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
local notation "eAxis" => QFTInfra.CFT.axis (d := 2)
local notation "axialJet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}


def coordinates (p : Equiv.Perm (Fin 3)) : Point 2 ≃L[ℝ] Point 2 where
  toFun x := x ∘ p
  invFun x := x ∘ p.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_apply (p i)
  continuous_invFun := continuous_pi fun i => continuous_apply (p.symm i)

theorem integral_coordinates (p : Equiv.Perm (Fin 3)) (f : Point 2 → ℝ) :
    (∫ y, f (coordinates p y)) = ∫ y, f y := by
  have hp : MeasurePreserving (Stress.Fixed.Construction.Mesh.Grid.Cube.point p (fun _ => true))
      volume volume := Stress.Fixed.Construction.Mesh.Root.Frame.turn_preserving _
  refine Eq.trans ?_ (hp.integral_comp' f)
  refine integral_congr_ae (.of_forall fun y => congrArg f ?_)
  funext i
  change y (p i) =
    Stress.Fixed.Construction.Mesh.Grid.turn
      (Stress.Fixed.Construction.Mesh.Grid.Cube.frame p (fun _ => true)) y i
  rw [Stress.Fixed.Construction.Mesh.Grid.Cube.coord]
  simp [Stress.direction]

theorem axis_coordinates (p : Equiv.Perm (Fin 3)) (i : Fin 3) :
    coordinates p (eAxis (p i)) = eAxis i := by
  funext j
  change eAxis (p i) (p j) = _
  simp [QFTInfra.CFT.axis,Pi.single_apply]

theorem axis_slope (p : Equiv.Perm (Fin 3)) (i : Fin 3) {χ : Point 2 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (y : Point 2) :
    fderiv ℝ (χ ∘ coordinates p) y (eAxis (p i)) =
      fderiv ℝ χ (coordinates p y) (eAxis i) := by
  rw [((hχ.differentiable (by simp) (coordinates p y)).hasFDerivAt.comp y
    (coordinates p).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg _ (axis_coordinates p i)

theorem Window.pull {z : Config 2 m} {χ : Point 2 → ℝ} (p : Equiv.Perm (Fin 3))
    (h : Window (coordinates p ∘ z) χ) : Window z (χ ∘ coordinates p) := by
  refine ⟨h.smooth.comp (coordinates p).contDiff,
    h.compact.comp_homeomorph (coordinates p).toHomeomorph,?_,?_⟩
  · exact h.one.comp_tendsto (by simpa only [map_zero] using (coordinates p).continuous.tendsto 0)
  · exact fun i => (h.away i).comp_tendsto ((coordinates p).continuous.tendsto _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
