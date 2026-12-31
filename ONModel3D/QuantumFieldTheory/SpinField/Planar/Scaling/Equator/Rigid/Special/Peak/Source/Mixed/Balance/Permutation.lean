module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Transfer
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing the position of a distinguished letter in a word
preserves its local charge and its directional derivative. -/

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

theorem permute_field (hz : Function.Injective (Fin.cons y z)) (p : Equiv.Perm (Fin m)) :
    Probe.field K hx (v ∘ p) (z ∘ p) y = Probe.field K hx v z y := by
  ext i j
  have hs : Function.Injective (Fin.cons y (z ∘ p)) := by
    obtain ⟨hh,hi⟩ := Fin.cons_injective_iff.mp hz
    exact Fin.cons_injective_iff.mpr ⟨fun ⟨a,h⟩ => hh ⟨p a,h⟩,hi.comp p.injective⟩
  let w (k) := sites t (Probe.step k)
  have ht (q : Point 2) : Tendsto
      (fun k => Stress.position (mesh (terminal (t (Probe.step k)))) (w k q))
      (Probe.filter u) (𝓝 q) := (placed g.tends q).comp Probe.step_limit
  refine tendsto_nhds_unique (Probe.moving K hx _ hs (p := fun k a => w k (z (p a)))
    (w := fun k => w k y) (tendsto_pi_nhds.mpr fun a => ht (z (p a))) (ht y) i j)
    ((Probe.moving K hx _ hz (p := fun k a => w k (z a)) (w := fun k => w k y)
      (tendsto_pi_nhds.mpr fun a => ht (z a)) (ht y) i j).congr fun k => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Probe.list,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  exact congrArg (_ * ·) (Equiv.prod_comp p (fun a =>
    slots ν t X v (Probe.step k) a (moveSpin (w k (z a)) σ))).symm

include hP A in
theorem permute_local (hz : Function.Injective z) (hV : Mode V) (p : Equiv.Perm (Fin m))
    (i : Fin m) :
    localCharge K hx (v ∘ p) (z ∘ p) i V = localCharge K hx v z (p i) V := by
  obtain ⟨_,h⟩ := (isolated_small hz (p i)).exists
  have h' : Isolates (z ∘ p) i _ :=
    ⟨h.smooth,h.compact,h.here,fun j hj => h.there (p j) (p.injective.ne hj)⟩
  rw [local_eq K A hx _ hP (hz.comp p.injective) hV h',local_eq K A hx _ hP hz hV h]
  exact charge_congr fun _ hy => permute_field K hx v (flat_slope h.flat hz hy) p

include g in
theorem permute_derivative (hz : Function.Injective z) (p : Equiv.Perm (Fin m))
    (i : Fin m) (x : Point 2) :
    fderiv ℝ (A.H _ (v ∘ p)) (z ∘ p) (Pi.single i x) =
      fderiv ℝ (A.H _ v) z (Pi.single (p i) x) := by
  have along (v : Fin m → Symbol) (z : Config 2 m) (hi : Function.Injective z)
      (a : Config 2 m) : HasDerivAt (fun t : ℝ => A.H _ v (z+t • a))
        (fderiv ℝ (A.H _ v) z a) 0 := by
    have h : HasDerivAt (fun t : ℝ => z+t • a) a 0 := by
      simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z
    exact ((A.read _).analytic hi).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have ht : Tendsto (fun t : ℝ => z+t • (Pi.single (p i) x : Config 2 m)) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun t : ℝ => z+t • (Pi.single (p i) x : Config 2 m))
      by fun_prop).tendsto 0
  refine (along _ _ (hz.comp p.injective) _).unique
    ((along _ _ hz _).congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually ((UniqueCFT.isOpen_distinct_config _).eventually_mem hz)]
    with s hs
  have he : z ∘ p + s • (Pi.single i x : Config 2 m) =
      (z + s • (Pi.single (p i) x : Config 2 m)) ∘ p := by
    funext j k
    simp [Pi.single_apply,p.injective.eq_iff]
  rw [he,A.permute g.tends v hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
