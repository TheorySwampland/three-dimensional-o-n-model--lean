module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Index
import Mathlib.Tactic.Positivity

/-! Price the translated stress template directly at the same
lattice radius as the mixed scalar and magnetic readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open Thermal.Exclusion.Delete.Exterior (radius_limit)

def sampling (g : Grid hν u t) {r : ℝ} (hr : 0 < r) :
    Selection.Network.Mobius.Table.Mesh ν g.F g.p g.Q r where
  spacing := g.a
  radius i := ⌊r * terminal (t i)⌋₊
  site := g.cell
  vanishing := g.vanishing
  law := g.limit
  tracks := g.follows_cell
  scale := by
    have hn := tendsto_terminal.comp g.speed
    have ht := tendsto_nat_floor_div_atTop.comp (Real.tendsto_exp_atTop.comp g.speed)
    have hp := (radius_limit hn hr).mul ht
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    change (⌊r * terminal (t i)⌋₊:ℝ) / terminal (t i) * ((terminal (t i):ℝ)/exp (t i)) = _
    rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hi.ne'), g.scale, div_eq_inv_mul]

variable (K : Column g)

theorem tensor_price (i j : Fin 3) {r : ℝ} (hr : 0 < r) :
    ∃ B > 0, Priced ↑(filter u) (fun k => ⌊r * terminal (t (step k))⌋₊) (tensor K i j) B := by
  have hm := K.templates.size.2.2.1
  refine ⟨K.M / r ^ (3:ℝ) + 1, by positivity, ?_⟩
  let f := sampling g hr
  refine along (P := fun e n => IsBoundedObservable (g.read g.cell (scaledTemplate K.Δ e (K.table i j)) n) ∧
    DependsOn (g.read g.cell (scaledTemplate K.Δ e (K.table i j)) n) (box (f.radius n) : Set Site) ∧
    prediction (g.read g.cell (scaledTemplate K.Δ e (K.table i j)) n) (f.radius n) ≤ K.M / r ^ (3:ℝ) + 1) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with e he
  have hd : 2*e < r := by linarith only [he.2]
  have hs := f.inside (hν := hν) (scaled_ball K.templates i j he.1 hd)
  have hp := K.templates.price i j e he.1 _ hd f _ one_pos
  filter_upwards [hs.filter_mono g.large, hp.filter_mono g.large] with n hn hn'
  exact ⟨g.bounded _ _ _,hn,hn'⟩

theorem walls (hx : Scalar u t X) (v : Fin m → Symbol) (i j : Fin 3) :
    Walls (filter u) (terminal ∘ t ∘ step) (list K X v i j) := by
  intro a r hr
  cases a using Fin.cases with
  | zero =>
    simp only [list, Fin.cons_zero]
    exact tensor_price K i j hr.1
  | succ a =>
    simp only [list, Fin.cons_succ, slots]
    cases v a with
    | none =>
      obtain ⟨B,hB,h⟩ := hx.price
      exact ⟨_, div_pos hB (pow_pos hr.1 3), step_limit.eventually (h r hr.1)⟩
    | some p =>
      obtain ⟨β,_,B,hB,h⟩ := magnetic_price (u := u) hν
      exact ⟨_,mul_pos hB (Real.rpow_pos_of_pos hr.1 _),
        step_limit.eventually (h g.tends p r hr)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
