module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Transfer
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An isolated scalar at the origin determines the action
at every translated scalar position. -/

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

def scalarAt (A : Table u ν t X) (v : Fin m → Symbol) (z : Config 2 m) (x : Point 2) :=
  A.H _ (Fin.cons none v) (Fin.cons x z)

include hx g in
theorem scalarAt_translate (hz : Function.Injective (Fin.cons x z)) :
    scalarAt A v (fun j => z j-x) =ᶠ[𝓝 0] (fun w => scalarAt A v z (w+x)) := by
  have ht : Tendsto (fun w => w+x) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun w => w+x) by fun_prop).tendsto 0
  have hc : Continuous (fun y : Point 2 => (Fin.cons y z : Config 2 (m+1))) :=
    continuous_iff_continuousAt.mpr fun y => (cons_analytic z y).continuousAt
  filter_upwards [(hc.continuousAt.tendsto.comp ht).eventually
    ((UniqueCFT.isOpen_distinct_config _).eventually_mem hz)] with w hw
  have he : (Fin.cons w (fun j => z j-x) : Config 2 (m+1)) =
      fun j => -x + (Fin.cons (w+x) z : Config 2 (m+1)) j := by
    funext i
    cases i using Fin.cases <;> simp; abel
  unfold scalarAt
  rw [he]
  exact A.translate g.tends hν hx _ hw (-x)

def HeadLaw (K : Column g) (hx : Scalar u t X) (A : Table u ν t X)
    (a : Symbol) (v : Fin m → Symbol) (V : Point 2 → Point 2) (d : Point 2 → ℝ) : Prop :=
  ∀ x z, Function.Injective (Fin.cons x z) →
    localCharge K hx (Fin.cons a v) (Fin.cons x z) 0 V =
      fderiv ℝ (A.H _ (Fin.cons a v)) (Fin.cons x z) (Pi.single 0 (V x)) +
      d x * A.H _ (Fin.cons a v) (Fin.cons x z)

theorem scalar (hV : Mode V) {d : Point 2 → ℝ}
    (h : ∀ z ∈ slice m, ∀ x, ∀ᶠ r in 𝓝[>] (0:ℝ),
      charge (Probe.field K hx (Fin.cons none v) (Fin.cons 0 z)) (fun y => V (y+x)) (enlarge r) =
        fderiv ℝ (scalarAt A v z) 0 (V x) + d x * scalarAt A v z 0)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) :
    HeadLaw K hx A none v V d := by
  intro x z hz
  let w := fun i => z i-x
  have he : (Fin.cons 0 w : Config 2 (m+1)) =
      fun j => (Fin.cons x z : Config 2 (m+1)) j - x := by
    funext j
    cases j using Fin.cases <;> simp [w]
  have hw : Function.Injective (Fin.cons 0 w) := by
    rw [he]
    exact fun _ _ h => hz (sub_left_injective h)
  obtain ⟨r,hr,hh⟩ := ((isolate_head hw).and (h w hw x)).exists
  have ht := translate_local K A hx (Fin.cons none v) hP hw hr x hV
  have hu : (fun a => (Fin.cons 0 w : Config 2 (m+1)) a + x) = Fin.cons x z := by
    simp only [he,sub_add_cancel]
  rw [hu] at ht
  have h₁ : scalarAt A v w =ᶠ[𝓝 0] fun y => scalarAt A v z (y+x) :=
    scalarAt_translate (g := g) A hx v hz
  rw [ht,hh,h₁.fderiv_eq,fderiv_comp_add_right,h₁.self_of_nhds,zero_add,
    ← prepend_derivative A v none hz]
  simp only [scalarAt,zero_add]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
