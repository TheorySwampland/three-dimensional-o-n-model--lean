module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Far.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cluster.Pass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the mixed table sample with a stress insertion. The experiment
and the mixed product use the same central observable and lattice placements. -/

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


open Selection.Network.Eliminate.Origin.Cap.Traction (seed fine fine_diagonal array)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Radial.Forecast.Experiment (shell shell_bounds)

variable (K : Column g) (hx : Scalar u t X) (v : Fin m → Symbol) (A : Table u ν t X)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) {D : ℝ}


structure Aligned (K : Column g) (X : ℕ → Observable) : Prop where
  scale : E.N = terminal ∘ t
  input : E.X = X
  dimension : E.Δ = K.Δ
  table : E.W = K.table
  family : ∀ T i, E.family T i = X i * g.read g.cell T i

variable {K} (h : Aligned E K X)
    (hl : Tendsto (fun i => (r i:ℝ)/E.N i) u (𝓝 (1/128)))
    (hd : Priced ↑u r (distant ν t X v p) B)
    (hy : Reading E.C E.N E.j (distant ν t X v p) 1 y)

def offset (E : Radial.Forecast.Experiment u P H) (i : ℕ) := ⌊(1:ℝ) * E.N i⌋₊

include h hl hd hy in
theorem sample {T : Selection.Network.Mobius.Table} (he : E.ready 1 T) :
    Tendsto (Probe.observe g X (Fin.cons none v) (prepend p (offset E)) g.cell T)
      u (𝓝 (E.test 1 T y)) := by
  obtain ⟨x,hr⟩ := he.reads
  obtain ⟨q,d,M,hd',hq,_,hc,hb⟩ := he
  have ho : Tendsto (fun i => (offset E i:ℝ)/E.N i) u (𝓝 1) :=
    radius_limit E.planes.top one_pos
  rw [E.test_apply one_pos hr]
  refine (pairing E v hν hq hc (by linarith) (by norm_num) hl hd hr hy ho).congr fun i => ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change E.family T i σ * _ =
    g.read g.cell T i σ * Probe.pack ν t X (Fin.cons none v) (prepend p (offset E)) i σ
  rw [h.family,Pi.mul_apply,pack_head]
  ring

variable [CompleteSpace H] [CompleteSpace P.E]
    (hp : Probe.approaches u t p (fun j => z j - axisPoint 1))
    (hD : 32*E.b < D) (hR : 2^14*D < 1)

include A h hl hd hy hp hD hR hP in
theorem tensor {w : Point 2} (hw : w ∈ Radial.Forecast.Experiment.shell D)
    (hz : Function.Injective (Fin.cons w (Fin.cons 0 z))) :
    Probe.field K hx (Fin.cons none v) (Fin.cons 0 z) w =
      E.response 1 (Fin.elim0 : Fin 0 → Mark) 0 y w := by
  have ho : Tendsto (fun i => (offset E i:ℝ)/terminal (t i)) u (𝓝 1) := by
    simpa only [offset,h.scale,Function.comp_apply] using radius_limit E.planes.top one_pos
  have hp' := track g.tends ho hp
  rw [show (fun j => axisPoint 1 + (z j - axisPoint 1)) = z from funext fun j => by abel] at hp'
  let c : Config 2 (0+1) := Fin.cons w (0 : Config 2 0)
  have hh : E.Clear 1 c := E.empty_shell (by linarith only [hR]) hD hw
  obtain ⟨_,_,ha⟩ := E.test_array hh
  have ht : Tendsto (fun e : ℝ => (c,fun _ : Fin (0+1) => e)) (𝓝[>] 0) (𝓝 c ×ˢ fine (0+1)) :=
    tendsto_const_nhds.prodMk fine_diagonal
  ext i j
  let μ : Fin (0+1) → Mark := Fin.cons (.inr (i,j)) Fin.elim0
  have hl' := (E.limit hh μ y).comp fine_diagonal
  have hs := Probe.limit (f := fun e => Probe.observe g X (Fin.cons none v)
    (prepend p (offset E)) g.cell (array E.Δ E.W (fun _ => e) μ c))
    ((ht.eventually ha).mono fun _ he => sample E v h hl hd hy (he μ).1) hl'
  refine tendsto_nhds_unique (Probe.placed_limit K hx (Fin.cons none v) A hP hp' hz i j)
    (hs.congr fun k => ?_)
  simp only [c,μ,array,h.dimension,h.table, Fin.prod_univ_succ,Fin.cons_zero,seed,
    Finset.univ_eq_empty,Finset.prod_empty,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Far
end
