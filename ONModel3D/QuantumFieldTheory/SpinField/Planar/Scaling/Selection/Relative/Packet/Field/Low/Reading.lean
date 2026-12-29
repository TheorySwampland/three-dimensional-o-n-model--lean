module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Limit
import Mathlib.Tactic.Positivity

/-! The remote limits are linear in every regular input.
Taking one additional posterior step gives the dilation factor,
without approximation on the symbol or a change of alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation

open Critical MeasureTheory Reference Meet.Reading Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (space)
open LocalTest (regular reverse)
open Orbit.Moment (size)
open Meet.Restart.Layer (unitTest reverse_unit)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (a : Observation v d w)

def read : regular v.fixed →ₗ[ℝ] ℝ where
  toFun x := (a.limit x).choose
  map_add' x y := by
    refine tendsto_nhds_unique (a.limit (x+y)).choose_spec.1
      (((a.limit x).choose_spec.1.add (a.limit y).choose_spec.1).congr fun k => ?_)
    rw [Submodule.coe_add,map_add]
  map_smul' c x := by
    refine tendsto_nhds_unique (a.limit (c • x)).choose_spec.1
      (((a.limit x).choose_spec.1.const_smul c).congr fun k => ?_)
    rw [Submodule.coe_smul_of_tower,map_smul]

theorem tendsto (x : regular v.fixed) :
    Tendsto (fun k => a.gauge d k x.val) atTop (𝓝 (a.read x)) :=
  (a.limit x).choose_spec.1

theorem read_bound (x : regular v.fixed) :
    ‖a.read x‖ ≤ a.cost * size v.fixed 3 2 x.val :=
  (a.limit x).choose_spec.2

theorem controlled : Controlled a.read :=
  ⟨3,2,le_rfl,a.cost,a.cost_nonneg,a.read_bound⟩

theorem local_read {x : regular v.fixed} {n : ℕ} {f : (↥(box n) → A) → ℝ}
    (hx : x.val = (Hilbert.tests v.q).expand (box n) f) :
    a.read x = (Model.ball n).val^d * ⟪(v.cylinder f).read v.system,w⟫ := by
  have ht := a.tendsto x
  simp_rw [hx] at ht
  exact tendsto_nhds_unique ht (a.local_limit f)

theorem previous (x : regular v.fixed) (k : ℕ) :
    a.gauge d k (reverse v.estimates x).val =
      ((width m:ℝ)^d)⁻¹ * a.gauge d (k+1) x.val := by
  have h : 0 < (width m:ℝ) := zero_lt_two.trans v.wide
  have he : a.scale (k+1) = (width m:ℝ) * a.scale k := by
    rw [Exterior.scale,Exterior.scale,pow_succ',mul_left_comm]
  rw [Exterior.gauge_apply,Exterior.gauge_apply,pow_succ,mul_apply_eq_comp,he,
    Real.mul_rpow h.le (a.scale_pos k).le,mul_assoc,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos h d).ne']
  rfl

theorem predict (x : regular v.fixed) :
    a.read (reverse v.estimates x) = ((width m:ℝ)^d)⁻¹ * a.read x := by
  have ht := ((tendsto_add_atTop_iff_nat 1).mpr (a.tendsto x)).const_mul ((width m:ℝ)^d)⁻¹
  exact tendsto_nhds_unique (a.tendsto _) (ht.congr fun k => (a.previous x k).symm)

theorem constant (hd : 0 < d) : a.read (unitTest v.estimates) = 0 := by
  have he := a.predict (unitTest v.estimates)
  rw [reverse_unit] at he
  have h₁ : 1 < (width m:ℝ)^d :=
    Real.one_lt_rpow (one_lt_two.trans v.wide) hd
  have h₂ : ((width m:ℝ)^d)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h₁
  exact (mul_eq_zero.mp (show (1-((width m:ℝ)^d)⁻¹) * a.read (unitTest v.estimates) = 0 by
    rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_pos.mpr h₂).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation
end
