module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Far.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Track the reflected word in the terminal mesh while the plane moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far

open Filter MeasureTheory Set Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open QFTInfra.CFT (axis)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Delete.Exterior (radius_limit time_order)
open Insertion (axisSite axisPoint)
open Selection.Threshold (Fiber)
open Peak.Wall.Width (Reading)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {Y Z : ℕ → Observable} {x y : H} {a b B : ℝ}
    {r q : ℕ → ℕ}


open QFTInfra.LatticeMaximalCorrelation renaming translate → shiftSpin

def prepend (p : ℕ → Fin m → Site) (q : ℕ → ℕ) (i : ℕ) : Fin (m+1) → Site :=
  Fin.cons 0 (placed p q i)

theorem track (ht : Tendsto t u atTop)
    (hq : Tendsto (fun i => (q i:ℝ)/terminal (t i)) u (𝓝 a))
    (hp : Probe.approaches u t p z) :
    Probe.approaches u t (prepend p q) (Fin.cons 0 (fun j => axisPoint a + z j)) := by
  have hs : Tendsto (fun j => Stress.position (mesh (terminal (t j))) (axisSite (q j))) u
      (𝓝 (axisPoint a)) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    by_cases hk : k = 2
    · subst k
      simp only [axisPoint, Pi.single_eq_same]
      refine (hq.const_mul 2).congr' ?_
      filter_upwards [(tendsto_terminal.comp ht).eventually_gt_atTop 0] with j hj
      change 0 < terminal (t j) at hj
      simp only [Stress.position, axisSite, Pi.single_eq_same, mesh_val hj, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, div_eq_mul_inv]
      ring
    simp [Stress.position, axisSite, axisPoint, Pi.single_eq_of_ne hk]
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    refine tendsto_const_nhds.congr fun i => ?_
    funext k
    simp [prepend,Stress.position]
  | succ j =>
    rw [Fin.cons_succ]
    refine (hs.add (tendsto_pi_nhds.mp hp j)).congr fun i => ?_
    funext k
    simp [prepend,placed,Stress.position,mul_add]

variable (v : Fin m → Symbol)

theorem pack_head (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ → ℝ)
    (X : ℕ → Observable) (p : ℕ → Fin m → Site) (q : ℕ → ℕ) (i : ℕ) (σ : SpinConfiguration 2) :
    Probe.pack ν t X (Fin.cons none v) (prepend p q) i σ =
      X i σ * Probe.pack ν t X v (placed p q) i σ := by
  have he : shiftSpin 0 σ = σ := funext fun j => by simp [shiftSpin]
  simp only [Probe.pack,Transfer.group,Fin.prod_univ_succ,prepend,slots,Fin.cons_zero,
    Fin.cons_succ,slot,he]

variable (A : Table u ν t X)
    (hfree : IsFreeBoundaryState betaChi ν) (ht : Tendsto t u atTop)
    (hN : E.N = terminal ∘ t) (hX : E.X = X)
    (hp : Probe.approaches u t p z)
    (hl : Tendsto (fun i => (r i:ℝ)/E.N i) u (𝓝 (1/128)))
    (hd : Priced ↑u r (distant ν t X v p) B)

include hfree ht hN hX hp hl hd in
theorem value (hb : E.b < a) (ha : 1/128 < a)
    (hx : Reading E.C E.N E.j E.X a x)
    (hy : Reading E.C E.N E.j (distant ν t X v p) a y)
    (hz : Function.Injective (Fin.cons (0 : Point 2) (fun j => axisPoint a + z j))) :
    (⟪x,y⟫_ℂ).re =
      A.H _ (Fin.cons none v) (Fin.cons 0 (fun j => axisPoint a + z j)) := by
  have hq := radius_limit E.planes.top (show 0 < a by linarith)
  have hm := pairing E v hfree E.ratio E.setup.priced hb ha hl hd hx hy hq
  rw [hX] at hm
  let q' (i) := ⌊a * E.N i⌋₊
  have hu : Tendsto (fun i => (q' i:ℝ)/terminal (t i)) u (𝓝 a) := by
    simpa only [hN,Function.comp_apply,q'] using hq
  refine tendsto_nhds_unique hm (((A.read (Fin.cons none v)).moving hz (track ht hu hp)).congr
    fun i => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact pack_head v ν t X p q' i σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far
end
