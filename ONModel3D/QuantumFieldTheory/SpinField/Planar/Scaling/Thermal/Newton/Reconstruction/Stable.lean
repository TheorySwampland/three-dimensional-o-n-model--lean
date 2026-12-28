module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit

/-! Half-plane stability below the threshold. Uniqueness of the isotropic
phase gives convergence of periodic tables without any assumption that
the susceptibility diverges at the current temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Decay
open Collision (State UnitFn moment Window)
open scoped Topology

private theorem limit_table {β : ℝ} (hb : 0 < β) (P M : Multiset Duration.Window) :
    Tendsto (fun k => Product.table (N := 2) Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β)
      (0 : Fin 2) 1 (P.map (Duration.push (dyadicProjection k)))
      (M.map (Duration.push (dyadicProjection k)))) atTop
      (𝓝 (Duration.windowed 0 1 (XY.freeState β) P M)) := by
  have hl : Tendsto (fun k => torusState 2 β (dyadicProjection k)) atTop (𝓝 (XY.freeState β)) := by
    rw [XY.freeState_eq_isotropic hb.le (uniqueIsotropic_two hb)]
    exact (uniqueIsotropic_two hb).tendsto_torus tendsto_const_nhds eventually_injOn_dyadic
  have hw : Tendsto (fun k => Duration.windowed 0 1 (torusState 2 β (dyadicProjection k)) P M)
      atTop (𝓝 (Duration.windowed 0 1 (XY.freeState β) P M)) := by
    simp only [Duration.windowed_re]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl
      (BoundedContinuousFunction.mkOfCompact
        ⟨_, Complex.continuous_re.comp (Duration.continuous_spread (N := 2) 0 1 P M)⟩)
  simp only [Duration.windowed_torus] at hw
  exact hw

private theorem window {ν : State} (hν : Return.Active ν) :
    Collision.Stable.HalfPlane (fun w : Duration.Window => 0 ≤ w)
      (fun p n => (Duration.windowed 0 1 ν p n : ℂ)) := by
  obtain ⟨β, hb, rfl⟩ := hν
  classical
  let F (k : ℕ) : Collision.Stable.Data Duration.Window := fun p n =>
    Product.table (N := 2) Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) (0 : Fin 2) 1
      (p.map (Duration.push (dyadicProjection k))) (n.map (Duration.push (dyadicProjection k)))
  refine Collision.Stable.HalfPlane.of_tendsto (F := F) (L := atTop)
    (Eventually.of_forall fun k => ?_) ?_
  · exact (Collision.Stable.graph_window (N := 2) (u := Prod.fst) (v := torusTarget (dyadicProjection k))
      (by decide : (0 : Fin 2) ≠ 1) (J := fun _ => β) (fun _ => hb.1.le)).pull
        (Duration.push (dyadicProjection k)) (fun _ hw => Duration.push_nonneg _ hw)
  · intro p n _ _
    simpa only [F, Multiset.map_coe, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (limit_table hb.1 p n)

theorem law_halfPlane {ν : State} {S : LatticeFamily} (hν : Return.Active ν)
    (hS : IsRawField S) (z : UnitFn) (a : Spacing) :
    Collision.Stable.HalfPlane Window (moment (law ν S z a)) := by
  refine ((window hν).pull (V := Window) (Collision.Split.weight z a)
    (fun _ hu => Collision.Split.weight_nonneg z a hu)).congr ?_
  intro p n hp hn
  have he := Collision.Split.table ν hS z a (p := p) (n := n)
    (fun f hf => (hp f hf).1) (fun f hf => (hn f hf).1)
  rw [← he]
  exact (law_moment_sign hν hS z a hp hn).1.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
