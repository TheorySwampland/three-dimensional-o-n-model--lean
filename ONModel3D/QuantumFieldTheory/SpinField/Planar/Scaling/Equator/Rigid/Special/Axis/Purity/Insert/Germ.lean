module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Actual
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical germ of the energy and momentum densities. Their heat
parameters extend on either side, and the growth order is three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Cone.Physical (translation)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

variable {a b c : ℝ}

namespace Column

/-- Positive heat can be split off on either side at all small scales. -/
theorem approx_heat (k : Fin 3) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, κ c * X.approx hW k a b e = X.approx hW k (c+a) b e ∧
      X.approx hW k a b e * κ c = X.approx hW k a (c+b) e := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  have h₃ : 16*L < c+a := by linarith only [h₁,hc]
  have h₄ : 16*L < c+b := by linarith only [h₂,hc]
  filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
  have hZ := X.clean k he.1 (show 2*e < L by linarith only [he.2])
  let P := g.point g.follows_cell hL.le hZ
  unfold approx
  rw [← g.point_op hW g.follows_cell hL.le hZ h₁ h₂,
    ← g.point_op hW g.follows_cell hL.le hZ h₃ h₂,
    ← g.point_op hW g.follows_cell hL.le hZ h₁ h₄]
  refine ⟨P.heat_op hν hW g.tends Current.bounded_twist hL.le h₁ h₂ hc,?_⟩
  rw [add_comm c b]
  exact P.op_heat hν hW g.tends Current.bounded_twist hL.le h₁ h₂ hc

theorem value_heat (k : Fin 3) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    κ c * X.value hW k a b = X.value hW k (c+a) b ∧
      X.value hW k a b * κ c = X.value hW k a (c+b) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [Complex.ofReal_zero,zero_mul,time_zero,one_mul,mul_one,zero_add,and_self]
  have h := X.approx_heat hW k ha hb hc
  have hl := X.converges hW k ha hb
  exact ⟨tendsto_nhds_unique ((hl.const_mul (κ c)).congr' (h.mono fun _ he => he.1))
    (X.converges hW k (add_pos hc ha) hb),
    tendsto_nhds_unique ((hl.mul_const (κ c)).congr' (h.mono fun _ he => he.2))
    (X.converges hW k ha (add_pos hc hb))⟩

end Column

/-- Wick rotation in the time column of the stress tensor. -/
def phase (k : Fin 3) : ℂ := if k = 0 then -1 else Complex.I

theorem phase_norm (k : Fin 3) : ‖phase k‖ = 1 := by
  unfold phase
  split <;> simp

/-- The physical germ of energy density and the two momentum densities. -/
def germ : Radial.Germ (Radial.travel (translation hν hW g.tends)) κ (Fin 3) where
  op k a b := phase k • X.value hW k a b
  left k {a b c} ha hb hc := by
    rw [mul_smul_comm,(X.value_heat hW k ha hb hc).1]
  right k {a b c} ha hb hc := by
    rw [smul_mul_assoc,(X.value_heat hW k ha hb hc).2]
  order := 3
  bound k := by
    obtain ⟨C,hC,h⟩ := X.norm_bound hW
    refine ⟨C,hC.le,fun a ha => ?_⟩
    rw [norm_smul,phase_norm,one_mul]
    exact_mod_cast h k ha.1 le_rfl le_rfl

theorem germ_op (k : Fin 3) (a b : ℝ) :
    (germ hW X).op k a b = phase k • X.value hW k a b := rfl

theorem germ_zero (a b : ℝ) : (germ hW X).op 0 a b = -X.value hW 0 a b := by
  rw [germ_op,phase,ite_eq_left rfl,neg_one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
