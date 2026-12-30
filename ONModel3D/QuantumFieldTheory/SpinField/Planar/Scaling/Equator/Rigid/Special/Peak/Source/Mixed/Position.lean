module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Unit
import Mathlib.Tactic.FieldSimp

/-! Read both local observables and the magnetic sites in one
coordinate system. Physical time has an integer mesh in the
analytic charts and a real exponential mesh in the observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid)
open Peak.Wall (terminal tendsto_terminal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t) {m : ℕ}

def symbols (k : Fin m → Fin 2) : Fin (m+2) → Symbol :=
  Fin.cons none (Fin.cons none (some ∘ k))

def marked {Y : Type*} [Zero Y] (w : Y) (z : Fin m → Y) : Fin (m+2) → Y :=
  Fin.cons 0 (Fin.cons w z)

theorem position_mesh {v : ℕ → Site} {x : Point 2}
    (hx : Tendsto (fun i => Stress.position (g.a i) (v i)) u (𝓝 x)) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) (v i)) u (𝓝 x) := by
  have hr := tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp g.tends)
  have hc := (hr.inv₀ one_ne_zero).smul hx
  rw [inv_one, one_smul] at hc
  refine hc.congr' ?_
  filter_upwards [(tendsto_terminal.comp g.tends).eventually_gt_atTop 0] with i hi
  change 0 < terminal (t i) at hi
  have hp : 0 < (terminal (t i) : ℝ) := Nat.cast_pos.mpr hi
  funext k
  change ((terminal (t i) : ℝ) / exp (t i))⁻¹ * ((g.a i).val * (v i k : ℝ)) =
    (mesh (terminal (t i))).val * (v i k : ℝ)
  rw [mesh_val hi, g.scale]
  field_simp

theorem grid_limit {v : ℕ → Site} {x : Point 2}
    (hx : Tendsto (fun i => Stress.position (g.a i) (v i)) u (𝓝 x))
    {sites : ℕ → Point 2 → Site} (hsites : g.Follows sites) (z : Config 2 m) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ marked (v i) (sites i ∘ z)) u
      (𝓝 (marked x z)) := by
  refine tendsto_pi_nhds.mpr fun k => ?_
  cases k using Fin.cases with
  | zero =>
    refine tendsto_const_nhds.congr fun i => ?_
    funext j
    simp [marked, Stress.position]
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      simpa only [Function.comp_apply, marked, Fin.cons_succ, Fin.cons_zero] using
        position_mesh g hx
    | succ k =>
      simpa only [Function.comp_apply, marked, Fin.cons_succ] using
        position_mesh g ((hsites (z k) (Set.mem_univ _)).mono_left g.large)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
