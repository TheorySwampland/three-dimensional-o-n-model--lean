module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Total

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Transfer
import UniqueCFT.Field.AnalyticGeometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the isolated equations in an arbitrary order, moving
each letter in turn to the first position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Planar.Stress (Tensor)
open Planar.Stress.Fixed.Construction.Response (transpose_integrable)
open Planar.Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge)
open scoped ContDiff Topology

variable {T : Point 2 → Tensor} {V : Point 2 → Point 2} {χ : Point 2 → ℝ}
    {U : Set (Point 2)} {m : ℕ} {z : Config 2 m}

open Critical NonGaussian
open Stress.Fixed (Observable IsBoundedObservable)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (beyond Mark Free₀ tensorAt)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge_zero_view density_support Decays)
open Selection.Network.Eliminate.Origin.Cap

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} (K : Column g) (A : Table u ν t X) (hx : Scalar u t X)
    (v : Fin m → Symbol) {r : ℝ}

open Planar.Stress.Fixed.Gap.Tower.Charge (Flat Isolates isolated_small)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
  (density_continuous enlarge_compact enlarge_smooth enlarge_slope enlarge_one)
open Planar.Stress.Fixed.Gap.Visitor.Global (scaled)
variable {ψ : Point 2 → ℝ} {i : Fin m} (hP : g.Q ∈ primaryLaws ν g.F g.p)


open Peak.Wall (terminal)
open Stress.Fixed.Construction.Response (mesh)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {y x : Point 2}

open Planar.Stress.WardFlux (specialField specialFrame jac_special jac_id jac)
open Traction (primaryRate)
local notation "ax" => QFTInfra.CFT.axis (d := 2)
local notation "jet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

variable {d : Symbol → Point 2 → ℝ}

include hP in
theorem at_letter (hV : Mode V)
    (h : ∀ (a : Symbol) (w : Fin m → Symbol), HeadLaw K hx A a w V (d a))
    (w : Fin (m+1) → Symbol) {y : Config 2 (m+1)} (hy : Function.Injective y)
    (i : Fin (m+1)) :
    localCharge K hx w y i V =
      fderiv ℝ (A.H _ w) y (Pi.single i (V (y i))) + d (w i) (y i) * A.H _ w y := by
  let p := Equiv.swap (0:Fin (m+1)) i
  have he : p 0 = i := Equiv.swap_apply_left ..
  have hp : Function.Injective (Fin.cons ((y ∘ p) 0) (Fin.tail (y ∘ p))) := by
    rw [Fin.cons_self_tail]
    exact hy.comp p.injective
  have hl := h ((w ∘ p) 0) (Fin.tail (w ∘ p)) _ _ hp
  rw [Fin.cons_self_tail, Fin.cons_self_tail,permute_local K A hx w hP hy hV p 0,
    permute_derivative (g := g) A w hy p 0, A.permute g.tends w hy p,
    Function.comp_apply,Function.comp_apply,he] at hl
  exact hl

include hP in
theorem equation (hV : Mode V) (he : Radial.Panel.Vanishing V)
    (h : ∀ {n : ℕ} (a : Symbol) (w : Fin n → Symbol), HeadLaw K hx A a w V (d a))
    (hz : Function.Injective z) :
    fderiv ℝ (A.H _ v) z (V ∘ z) + (∑ i, d (v i) (z i)) * A.H _ v z = 0 := by
  have h₁ (i : Fin m) : localCharge K hx v z i V =
      fderiv ℝ (A.H _ v) z (Pi.single i (V (z i))) + d (v i) (z i) * A.H _ v z := by
    cases m with
    | zero => exact i.elim0
    | succ m => exact at_letter K A hx hP hV h v hz i
  have h₂ : ∑ i, (Pi.single i (V (z i)) : Config 2 m) = V ∘ z := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h₃ := cancel K A hx v hP hz hV he
  simp only [h₁,Finset.sum_add_distrib,← map_sum,h₂,← Finset.sum_mul] at h₃
  exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
