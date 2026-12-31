module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two heat orders supply a uniform cost for any intervening
probe, and give the exact scalar for each stress entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter MeasureTheory StatisticalMechanics NonGaussian Critical Metric
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Axis.Purity.Insert (Grid Column Location)
open Axis.Purity.Insert.Rotation (turned sign π cellValue)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled scaled_ball tensorAt Mark)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t}
    {W : Ultrafilter (ℕ × ℕ)} {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {a b c s ρ M : ℝ} {y : Location} {Λ : Table →ₗ[ℝ] ℝ}
    {x w : Hilbert hν (nested_le U hW) g.tends}

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "R" => travel (translation hν hW g.tends)

namespace Opening

theorem Shared.cost {C : ℝ} (h : Shared g hW Λ y a b w x)
    (hc : ∀ {π Z ρ a b M}, g.Follows π → 0 < ρ → Z ∈ Clean (ball 0 ρ) →
      16*ρ < a → 16*ρ < b → Priced hν g.F g.p g.Q Z ρ M → ‖g.op hW π Z a b‖ ≤ C*M)
    {Z : Table} (hρ : 0 < ρ) (hZ : Z ∈ Clean (ball 0 ρ)) (ha : 16*ρ < a)
    (hb : 16*ρ < b) (hp : Priced hν g.F g.p g.Q Z ρ M) :
    |Λ (Table.place y Z)| ≤ C * ‖w‖ * ‖x‖ * M := by
  obtain ⟨ξ,hξ,ht⟩ := h
  rw [ht hρ hZ ha hb]
  have hn := hc hξ hρ (turned_ball hρ hZ) ha hb (turned_price hp)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left ((g.op hW ξ (turned Z) a b).le_of_opNorm_le hn _)
    (norm_nonneg _)).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  ring

def element (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (K : Column g)
    (i j : Fin 3) (y : Location) (a b : ℝ) (w x : Hilbert hν (nested_le U hW) g.tends) : ℂ :=
  ⟪travel (translation hν hW g.tends) (0,-lateral y) w,
    ((sign i * sign j) • cellValue hW K (π j) (π i) a b)
    (travel (translation hν hW g.tends) (0,-lateral y) x)⟫_ℂ

theorem Shared.entry (h : Shared g hW Λ y a b w x) (K : Column g)
    (ha : 0 < a) (hb : 0 < b) (i j : Fin 3) :
    Tendsto (fun e => Λ (Table.place y
      (Selection.Network.Eliminate.Origin.Cap.Traction.scaled K.Δ e (K.table i j)))) (𝓝[>] (0:ℝ))
      (𝓝 (element hW K i j y a b w x).re) := by
  obtain ⟨ξ,hξ,ht⟩ := h
  let L := min a b / 32
  have hl : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [min_le_left a b,ha]
  have h₂ : 16*L < b := by unfold L; linarith only [min_le_right a b,hb]
  have hv := Axis.Purity.Insert.Rotation.transfer hW K i j ha hb (ρ := fun _ => ξ)
    (fun _ _ => hξ) (Axis.Purity.Insert.Rotation.vary hW K (π j) (π i) ha hb (fun _ _ => hξ))
  have hh : Continuous fun A : H →L[ℂ] H =>
      (⟪travel (translation hν hW g.tends) (0,-lateral y) w,A (travel (translation hν hW g.tends) (0,-lateral y) x)⟫_ℂ).re :=
    Complex.continuous_re.comp (continuous_const.inner (continuous_id.clm_apply continuous_const))
  refine ((hh.tendsto _).comp hv).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hl)] with e he
  exact (ht hl (scaled_ball K.templates i j he.1 (by linarith only [he.2])) h₁ h₂).symm

end Opening

namespace Vertical

structure Slab (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (s c : ℝ) (Λ : Table →ₗ[ℝ] ℝ) (w x z u : Hilbert hν (nested_le U hW) g.tends) : Prop where
  early : ∀ {y : Location}, c < y 2 → y 2 < s →
    Opening.Shared g hW Λ y (s-y 2) (y 2-c) w x
  late : ∀ {y : Location}, s < y 2 → Opening.Shared g hW Λ y c (y 2-s) z u

variable {z u : Hilbert hν (nested_le U hW) g.tends}

theorem Slab.priced (h : Slab g hW s c Λ w x z u) (_hs : 0 < s) (he : s = 3*c) :
    PricedAt hν g.F g.p g.Q s Λ := by
  obtain ⟨C,hC,hb⟩ := g.op_norm hW
  let K := max 1 (max (C*‖w‖*‖x‖) (C*‖z‖*‖u‖))
  refine ⟨K,le_max_left ..,?_⟩
  intro y ρ M T hρ hT h₁ h₂ hp
  have hn := hp.nonneg g.cluster hρ.le
  rcases lt_or_ge (y 2) s with hy|hy
  · rw [abs_of_neg (sub_neg.mpr hy)] at h₁ h₂
    have hm := h.early (y := y) (by linarith) hy
    exact (hm.cost hb hρ hT (by linarith) (by linarith) hp).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hn)
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h₁ h₂
  have hm := h.late (y := y) (by linarith)
  exact (hm.cost hb hρ hT (by linarith) h₁ hp).trans
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hn)

end Vertical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
end
