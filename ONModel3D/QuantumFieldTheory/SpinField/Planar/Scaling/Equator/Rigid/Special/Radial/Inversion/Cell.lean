module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Germ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At positive height inversion mixes all nine tensor entries.
Use the same cell limit for every consistent lattice sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Axis.Purity.Insert (Grid Column)
open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled scaled_ball)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => Equator.Loop.Time.Light.Plane.time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

open Axis.Purity.Insert.Rotation (cellValue cell_limit)

theorem cell_zero (i : Fin 3) (a b : ℝ) : cellValue hW X i 0 a b = X.value hW i a b := rfl

variable {a b c : ℝ}

theorem cell_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (i j : Fin 3) {L a b : ℝ}, 0 < L → L ≤ a → L ≤ b →
      ‖cellValue hW X i j a b‖ ≤ C*L^(-(3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := g.op_norm hW
  have hM := X.templates.size.2.2.1
  refine ⟨C*X.M*32^(3:ℝ),by positivity,fun i j {L a b} hL ha hb => ?_⟩
  refine le_of_tendsto (cell_limit hW X i j (hL.trans_le ha) (hL.trans_le hb)).norm ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < L/64 by positivity)] with e he
  have h₀ : 2*e < L/32 := by linarith only [he.2]
  refine (h g.follows_cell (by positivity : 0 < L/32) (scaled_ball X.templates i j he.1 h₀)
    (show 16*(L/32) < a by linarith only [ha,hL]) (show 16*(L/32) < b by linarith only [hb,hL])
    (X.templates.price i j e he.1 _ h₀)).trans_eq ?_
  rw [Real.div_rpow hL.le (by norm_num),Real.rpow_neg hL.le,div_div_eq_mul_div]
  ring

/-- Positive heat can be split off on either side at all small scales. -/
private theorem approx_heat (i j : Fin 3) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, κ c * g.op hW g.cell (scaled X.Δ e (X.table i j)) a b =
      g.op hW g.cell (scaled X.Δ e (X.table i j)) (c+a) b ∧
      g.op hW g.cell (scaled X.Δ e (X.table i j)) a b * κ c =
      g.op hW g.cell (scaled X.Δ e (X.table i j)) a (c+b) := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  have h₃ : 16*L < c+a := by linarith only [h₁,hc]
  have h₄ : 16*L < c+b := by linarith only [h₂,hc]
  filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
  have hZ := scaled_ball X.templates i j he.1 (show 2*e < L by linarith only [he.2])
  let P := g.point g.follows_cell hL.le hZ
  rw [← g.point_op hW g.follows_cell hL.le hZ h₁ h₂,
    ← g.point_op hW g.follows_cell hL.le hZ h₃ h₂,
    ← g.point_op hW g.follows_cell hL.le hZ h₁ h₄]
  refine ⟨P.heat_op hν hW g.tends Current.bounded_twist hL.le h₁ h₂ hc,?_⟩
  rw [add_comm c b]
  exact P.op_heat hν hW g.tends Current.bounded_twist hL.le h₁ h₂ hc

theorem cell_heat (i j : Fin 3) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    κ c * cellValue hW X i j a b = cellValue hW X i j (c+a) b ∧
      cellValue hW X i j a b * κ c = cellValue hW X i j a (c+b) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [Complex.ofReal_zero,zero_mul,time_zero,one_mul,mul_one,zero_add,and_self]
  have h := approx_heat hW X i j ha hb hc
  have hl := cell_limit hW X i j ha hb
  exact ⟨tendsto_nhds_unique ((hl.const_mul (κ c)).congr' (h.mono fun _ he => he.1))
    (cell_limit hW X i j (add_pos hc ha) hb),
    tendsto_nhds_unique ((hl.mul_const (κ c)).congr' (h.mono fun _ he => he.2))
    (cell_limit hW X i j ha (add_pos hc hb))⟩

def tensorGerm : Germ (travel (Planar.Recovery.Plane.Cone.Physical.translation hν hW g.tends))
    κ (Fin 3 × Fin 3) where
  op k := cellValue hW X k.1 k.2
  left k {a b c} ha hb hc := (cell_heat hW X k.1 k.2 ha hb hc).1
  right k {a b c} ha hb hc := (cell_heat hW X k.1 k.2 ha hb hc).2
  order := 3
  bound k := by
    obtain ⟨C,hC,h⟩ := cell_bound hW X
    exact ⟨C,hC.le,fun a ha => by exact_mod_cast h k.1 k.2 ha.1 le_rfl le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
