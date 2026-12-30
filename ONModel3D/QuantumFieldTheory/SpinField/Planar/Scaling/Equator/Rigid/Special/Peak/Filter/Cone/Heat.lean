module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Start
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! At the identity the radial contraction is the sum of the two
heat derivatives. This determines the real time heat derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

open Ray (lower raise)

private theorem second_order :
    Tendsto (fun t : ℝ => t^2/(1-t^2)) (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun t : ℝ => t^2/(1-t^2)/t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd := (ht.pow 2).const_sub 1
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (ht.pow 2).div hd (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t h
    exact div_pos (pow_pos h.1 2) (sub_pos.mpr (by nlinarith [h.1,h.2]))
  have hv : Tendsto (fun t : ℝ => t/(1-t^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ht.div hd (by norm_num)
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  have ht₀ : 0 < t := h
  rw [div_right_comm, show t^2/t = t by field_simp]

variable (hh : Heats J l p)
include hh

omit [CompleteSpace H] in
theorem radial_rate (hx : x ∈ layer T d) :
    Rate (fun t => radial J l p ((1-t)/(1+t))) x ((-2*d:ℝ) • x) := by
  have hr : HasDerivAt (fun t : ℝ => ((1-t)/(1+t))^d) (-2*d) 0 := by
    refine ((((hasDerivAt_id' (0:ℝ)).const_sub 1).fun_div
      ((hasDerivAt_id' (0:ℝ)).const_add 1) (by norm_num)).rpow_const
        (p := d) (Or.inl (by norm_num))).congr_deriv ?_
    norm_num
  unfold Rate
  refine ((hr.smul_const x).tendsto_slope_zero_right).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t h
  have hv : (1-t)/(1+t) ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr h.2) (by linarith [h.1]),
      (div_le_one (by linarith [h.1])).mpr (by linarith [h.1])⟩
  rw [layer_power hh hx hv, zero_add, sub_zero, add_zero, div_one, Real.one_rpow, one_smul]

variable (hs : Levels (unitRadial J l p))
include hs

private theorem heat_rate_exists (hx : x ∈ layer T d) : ∃ y, Rate p x y := by
  have hj : J.act x ∈ layer T d := by
    have hu : exp (-1) ∈ Ioc (0:ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩
    rw [mem_layer]
    change radial J l p (exp (-1)) (J.act x) = _
    rw [← hh.radial_mirror hu]
    change J.act (T x) = _
    rw [mem_layer.mp hx, map_smulₛₗ, Complex.conj_ofReal]
  obtain ⟨y,hy⟩ : ∃ y, Rate (dual J p) (J.act x) y := ⟨_,dual_rate hh hs hj⟩
  refine ⟨J.act y,?_⟩
  unfold Rate at *
  refine ((J.act.continuous.tendsto _).comp hy).congr fun t => ?_
  rw [Function.comp_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, map_sub,
    dual, J.push_apply]
  simp only [J.twice, Complex.coe_smul]

theorem heat_rate (hx : x ∈ layer T d) :
    Rate p x (-((1/2:ℝ) • (lower J l p d x + raise J l p d x)) - d • x) := by
  obtain ⟨y,hy⟩ := heat_rate_exists hh hs hx
  let c (t : ℝ) := t^2/(1-t^2)
  have hl : Rate (fun t => stretch l (c t)) x 0 := by
    have hv := (stretch_rate hh hs hx).change second_order.1 second_order.2
    rwa [zero_smul] at hv
  have hi : Initial (fun t => stretch l (c t)) :=
    ⟨fun _ _ _ => (l _).norm_map _ |>.le,
      fun z => ((initial_stretch hh).strong z).comp second_order.1⟩
  have h := (dual_rate hh hs hx).product (hl.product hy hi) (initial_dual hh)
  have he : y = -((1/2:ℝ) • (lower J l p d x + raise J l p d x)) - d • x := by
    have hu := radial_rate hh hx
    have hv := hu.unique (h.congr (B := fun t => radial J l p ((1-t)/(1+t))) (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
      have ht₀ := ht.1
      have ht₁ := sub_pos.mpr ht.2
      have ht₂ : 0 < 1-t^2 := by nlinarith [ht.2]
      have hq : (1-(1-t)/(1+t))/(1+(1-t)/(1+t)) = t := by field_simp; ring
      have hr : (1+(1-t)/(1+t))^2/(4*((1-t)/(1+t))) = 1+c t := by
        unfold c
        field_simp
        ring
      rw [radial_apply, hq, hr]
      rfl))
    rw [zero_add] at hv
    rw [eq_sub_iff_add_eq'.mpr hv.symm]
    module
  rwa [← he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
