module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Sign
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.StateSign
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Sign
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Stable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import MaximalCorrelation.Covariance

/-! The signed quadratic deficit of one free row comes from the finite
torus signs. The argument passes through the same mesh tail as the
magnetic table, including for opposite windows that overlap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter StatisticalMechanics.PhaseDiagram Decay
open NonGaussian.Harmonic.Magnetic (mesh)
open FirstZero.Return (Tail)
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)
open scoped Topology

namespace Active

open Newton.Reconstruction (limit_table)
open Duration (Window push_nonneg)
open Graph.State (image)
variable {β : ℝ} {ν : Collision.State}

private theorem two_limit (hb : 0 < β) (f g : Window) :
    Tendsto (fun n => Graph.two (N := 2) Prod.fst (torusTarget (dyadicProjection n))
      (fun _ => β) 0 1 (image n f) (image n g)) atTop
      (𝓝 (Graph.State.two 0 1 (XY.freeState β) f g)) := by
  have h := limit_table hb {f} {g}
  simp only [Multiset.map_singleton] at h
  exact h

theorem deficit_limit (hb : 0 < β) (p f g : Window) :
    Tendsto (fun n => Graph.deficit (N := 2) Prod.fst (torusTarget (dyadicProjection n))
      (fun _ => β) 0 1 (image n p) (image n f) (image n g)) atTop
      (𝓝 (Graph.State.deficit 0 1 (XY.freeState β) p f g)) := by
  have ht := limit_table hb {p, p} {f, g}
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at ht
  exact ((two_limit hb p f).mul (two_limit hb p g)).sub (ht.div_const 2)

theorem deficit_nonneg (hν : Active ν) (x : Window) {f g : Window}
    (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ Graph.State.deficit 0 1 ν x f g := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact ge_of_tendsto' (deficit_limit hb.1 x f g) fun _ =>
    Graph.deficit_nonneg (N := 2) (by decide : (0 : Fin 2) ≠ 1) (fun _ => hb.1.le) _
      (push_nonneg _ hf) (push_nonneg _ hg)

theorem deficit_sq_le (hν : Active ν) {p : Window} (hp : 0 ≤ p) (x y : Window) :
    Graph.State.deficit 0 1 ν p x y ^ 2 ≤
      Graph.State.deficit 0 1 ν p x x * Graph.State.deficit 0 1 ν p y y := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact le_of_tendsto_of_tendsto' ((deficit_limit hb.1 p x y).pow 2)
    ((deficit_limit hb.1 p x x).mul (deficit_limit hb.1 p y y)) fun _ =>
      Graph.deficit_sq_le (N := 2) (by decide : (0 : Fin 2) ≠ 1)
        (fun _ => hb.1.le) (push_nonneg _ hp) _ _

end Active

open Collision

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {U : Tail} {f g u v : RealTest}

theorem Snapshot.defect_self_nonneg (h : Snapshot ν S z μ U) (hf : HasCompactSupport ⇑f)
    (hu : Window u) (hv : Window v) : 0 ≤ defect μ f f u v := by
  refine ge_of_tendsto' (tendsto_defect h.limit f f u v) fun j => ?_
  rw [lawAt, law_defect (ν j) h.raw z (mesh j) hf hu.1 hv.1]
  exact mul_nonneg zero_le_two
    ((h.free j).deficit_nonneg _
      (Split.weight_nonneg z (mesh j) hu) (Split.weight_nonneg z (mesh j) hv))

theorem Snapshot.defect_sq_le (h : Snapshot ν S z μ U) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) (hu : Window u) (hv : Window v) :
    defect μ f g u v ^ 2 ≤ defect μ f f u v * defect μ g g u v := by
  apply sq_le_of_quadratic
  intro t
  rw [← defect_quadratic h.regular.products]
  exact h.defect_self_nonneg ((hf.smul_left (f := fun _ => t)).add hg) hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
