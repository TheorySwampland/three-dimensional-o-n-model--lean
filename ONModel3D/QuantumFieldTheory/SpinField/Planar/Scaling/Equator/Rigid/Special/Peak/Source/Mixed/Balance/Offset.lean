module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Transfer
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common translation moves the sampling sites and the cutoff.
The stress response and the ordinary mixed table are stationary. -/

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

theorem translate_field (hz : Function.Injective (Fin.cons y z)) (x : Point 2) :
    Probe.field K hx v (fun i => z i + x) (y+x) = Probe.field K hx v z y := by
  ext i j
  let w (k) := sites t (Probe.step k)
  have ht (p : Point 2) : Tendsto
      (fun k => Stress.position (mesh (terminal (t (Probe.step k)))) (w k p))
      (Probe.filter u) (𝓝 p) := (placed g.tends p).comp Probe.step_limit
  have hw (p : Point 2) : Tendsto
      (fun k => Stress.position (mesh (terminal (t (Probe.step k)))) (w k x + w k p))
      (Probe.filter u) (𝓝 (p+x)) := by
    refine ((ht p).add (ht x)).congr fun k => ?_
    funext a
    simp [Stress.position,mul_add,add_comm]
  have hh : Function.Injective (Fin.cons (y+x) (fun i => z i + x)) := by
    have he : (Fin.cons (y+x) (fun i => z i + x) : Config 2 (m+1)) =
        (fun i => (Fin.cons y z : Config 2 (m+1)) i + x) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he]
    exact fun _ _ h => hz (add_right_cancel h)
  refine tendsto_nhds_unique (Probe.moving K hx v hh (p := fun k a => w k x + w k (z a))
    (w := fun k => w k x + w k y) (tendsto_pi_nhds.mpr fun a => hw (z a)) (hw y) i j)
    ((Probe.moving K hx v hz (p := fun k a => w k (z a)) (w := fun k => w k y)
      (tendsto_pi_nhds.mpr fun a => ht (z a)) (ht y) i j).congr' ?_)
  filter_upwards [Probe.step_limit.eventually hx.bounded] with k hk
  have hb (a) : IsBoundedObservable (Probe.list K X v i j k a) := by
    cases a using Fin.cases with
    | zero => exact g.bounded _ _ _
    | succ a => exact slot_bounded hk _
  have he : (Fin.cons (w k x+w k y) (fun a => w k x+w k (z a)) : Fin (m+1) → Site) =
      (fun a => w k x + (Fin.cons (w k y) (w k ∘ z) : Fin (m+1) → Site) a) := by
    funext a
    cases a using Fin.cases <;> simp
  rw [he]
  exact (product_translate hν hb _ _).symm

theorem translate_charge (hz : Function.Injective z) (h : Planar.Stress.Fixed.Gap.Tower.Charge.Flat z χ) (x : Point 2)
    (V : Point 2 → Point 2) :
    charge (Probe.field K hx v (fun i => z i+x)) V (fun y => χ (y-x)) =
      charge (Probe.field K hx v z) (fun y => V (y+x)) χ := by
  unfold charge
  rw [← integral_add_right_eq_self _ x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [density,fderiv_comp_sub,add_sub_cancel_right]
  by_cases hy : y ∈ range z
  · obtain ⟨i,rfl⟩ := hy
    obtain ⟨_,he⟩ := h i
    simp [he.fderiv_eq]
  rw [translate_field K hx v (Fin.cons_injective_iff.mpr ⟨hy,hz⟩)]

include hP A in
theorem translate_local (hz : Function.Injective z) (h : Isolates z i χ)
    (x : Point 2) (hV : Mode V) :
    localCharge K hx v (fun a => z a+x) i V =
      charge (Probe.field K hx v z) (fun y => V (y+x)) χ := by
  have hi : Function.Injective (fun i => z i + x) := fun _ _ he => hz (add_right_cancel he)
  have hf : Isolates (fun i => z i+x) i (fun y => χ (y-x)) := by
    simpa only [sub_eq_add_neg,neg_neg] using h.shift (-x)
  exact (local_eq K A hx v hP hi hV hf).trans (translate_charge K hx v hz h.flat x V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
