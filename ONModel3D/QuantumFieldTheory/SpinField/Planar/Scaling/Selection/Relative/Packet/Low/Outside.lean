module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A potential with zero root gradient is, on a large box, a report
of the letters outside its inner half up to a rapid error. Its
pairing with the root potential factors through one sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Outer distant support value cylinder_bound)
open Letter.Packet.Field.Plane (lift lift_norm lift_expand lift_eq partialSum partial_norm partial_local separated_table price price_nonneg)
open Stress.Insertion.Radial (Eigen Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)
open Meet.Restart.Layer (region gradient outer)
open Meet.Reading.Orbit.Insertion (Supported)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} (hj : Joint Q)

def screen (f : ∀ N : ℕ, (↥(box N) → A) → ℝ) (D : ℕ) : Radial.Ambient Q :=
  chart v.system hj 0 (Model.ball (D/8)) ((v.cylinder (f (D/8))).read v.system)

theorem factor (f : ∀ N : ℕ, (↥(box N) → A) → ℝ) {D k : ℕ} (hD : 16 ≤ D)
    {y : regular v.fixed} (hy : Supported (box k \ box (D/2)) y) :
    ⟪(Hilbert.tests v.q).expand (box (D/8)) (f (D/8)),y.val⟫ =
      ⟪screen (v := v) hj f D,lift v y.val⟫ := by
  let T := box k \ box (D/2)
  let M := D/8
  have hM : 8*M ≤ D := Nat.mul_div_le D 8
  obtain ⟨g,hg⟩ : ∃ g : (↥T → A) → ℝ, y.val = (Hilbert.tests v.q).expand T g :=
    ⟨_,hy.symm.trans ((Orbit.source v.fixed).localize_apply _ _)⟩
  have ho {i : Site} (hi : i ∈ T) : (D/2:ℕ) + (1:ℝ) ≤ ‖i‖ := by
    have hn := (Finset.mem_sdiff.mp hi).2
    rw [Critical.mem_box_norm,not_le] at hn
    obtain ⟨j,hj⟩ : ∃ j : Fin 3, ((D/2:ℕ):ℝ) < ‖i j‖ := by
      by_contra! h
      exact hn.not_ge ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr h)
    refine le_trans ?_ (norm_le_pi_norm i j)
    rw [Int.norm_eq_abs] at hj ⊢
    have hu : (((D/2:ℕ):ℤ):ℝ) < ((|i j|:ℤ):ℝ) := by
      rw [Int.cast_natCast,Int.cast_abs]
      exact hj
    have hz := Int.cast_le (R := ℝ).mpr (Int.add_one_le_iff.mpr (Int.cast_lt.mp hu))
    rw [Int.cast_add,Int.cast_natCast,Int.cast_one,Int.cast_abs] at hz
    exact hz
  have hr : (Model.ball M).val + 2 ≤ (D/2:ℕ) + (1:ℝ) := by
    change 2*((M:ℝ)+1)+2 ≤ _
    have h : 2*(M+1)+2 ≤ D/2+1 := by omega
    exact_mod_cast h
  have ht : distant (Model.ball M) T := by
    constructor
    · intro h
      have := ho h
      rw [norm_zero] at this
      linarith only [this,Nat.cast_nonneg (α := ℝ) (D/2)]
    intro i hi
    exact hr.trans ((ho hi).trans ((embed_norm i).symm.le.trans (Collision.norm_le_radius _)))
  obtain ⟨hm,hs⟩ := support v ht g
  have hd : Disjoint (box M) T := by
    refine Finset.disjoint_left.mpr fun i hi hu => ?_
    have h₁ := Critical.mem_box_norm.mp hi
    have h₂ := ho hu
    have h₃ : (M:ℝ) ≤ (D/2:ℕ) := by exact_mod_cast (show M ≤ D/2 by omega)
    linarith only [h₁,h₂,h₃]
  have hl : lift v y.val = hm.toLp _ := by
    rw [hg]
    exact Lp.ext ((lift_eq v T g).trans hm.coeFn_toLp.symm)
  have hp := Radial.pairing v.system 0 (Model.ball M) ((v.cylinder (f M)).vector v.system) ⟨_,hs⟩
  rw [screen,hl,chart_outer v.system 0 (Model.ball M) hj _ ⟨_,hs⟩]
  refine Eq.trans ?_ hp
  rw [hg,separated_table v.actual.draw hd,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(v.cylinder (f M)).represents v.system,hm.coeFn_toLp] with ω h₁ h₂
  rw [Real.inner_apply,h₁,h₂]
  rfl

theorem screen_norm {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) (D : ℕ) :
    ‖screen (v := v) hj f D‖ ≤ ‖x.val‖ := by
  rw [screen,LinearIsometry.norm_map]
  refine (cylinder_bound (v := v) _).trans ?_
  rw [← hf]
  exact partial_norm v x _

theorem balance (hz : gradient v.homogeneous v.estimates 0 x = 0)
    {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N)) :
    Tendsto (fun D => ⟪x.val,(region v.fixed v.homogeneous x D).val⟫ -
      ⟪screen (v := v) hj f D,lift v (region v.fixed v.homogeneous x D).val⟫) atTop (𝓝 0) := by
  obtain ⟨Y,k,hY,hc,hs⟩ := outer v.fixed v.homogeneous v.estimates hz
  let S := region v.fixed v.homogeneous x
  have ht := hc.tends.norm
  rw [norm_zero] at ht
  obtain ⟨d,C,hC,hb⟩ := hY 2 le_rfl
  let P := price v x (d+1)
  have hP : 0 ≤ P := price_nonneg ..
  have hl : Tendsto (fun D : ℕ => 8^(d+1)*P*C/((D:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hh := ((ht.const_mul (2*‖x.val‖)).add hl)
  rw [mul_zero,add_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hb,eventually_ge_atTop 16] with D hb hD
  let e := screen (v := v) hj f D
  let y := partialSum v x (D/8)
  have hY' : ‖(Y D).val‖ ≤ C * ((D:ℝ)+1)^d :=
    (Orbit.Moment.two_le le_rfl (LocalTest.regular_moment (Y D) 2)).trans hb
  have h₁ : |⟪x.val,(S D).val-(Y D).val⟫| ≤ ‖x.val‖ * ‖(S D).val-(Y D).val‖ :=
    abs_real_inner_le_norm _ _
  have h₂ : |⟪e,lift v ((S D).val-(Y D).val)⟫| ≤ ‖x.val‖ * ‖(S D).val-(Y D).val‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (screen_norm hj hf D) (lift_norm v _)
      (norm_nonneg _) (norm_nonneg _))
  have h₃ : |⟪x.val-y.val,(Y D).val⟫| ≤ 8^(d+1)*P*C/((D:ℝ)+1) := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (Field.Plane.tail v x (D/8) (d+1)) hY'
      (norm_nonneg _) (div_nonneg hP (by positivity))).trans ?_)
    have hq : (D:ℝ)+1 ≤ 8*(((D/8:ℕ):ℝ)+1) := by
      exact_mod_cast (show D+1 ≤ 8*(D/8+1) by omega)
    have hw := pow_le_pow_left₀ (by positivity) hq (d+1)
    rw [mul_pow] at hw
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = P*C*((D:ℝ)+1)^(d+1) := by ring
      _ ≤ P*C*(8^(d+1)*(((D/8:ℕ):ℝ)+1)^(d+1)) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg hP hC)
      _ = _ := by ring
  have h₄ : ⟪y.val,(Y D).val⟫ = ⟪e,lift v (Y D).val⟫ := by
    rw [hf (D/8)]
    exact factor hj f hD (hs D)
  have h₅ : ⟪x.val,(S D).val⟫ - ⟪e,lift v (S D).val⟫ =
      ⟪x.val,(S D).val-(Y D).val⟫ + ⟪x.val-y.val,(Y D).val⟫ -
        ⟪e,lift v ((S D).val-(Y D).val)⟫ := by
    rw [inner_sub_right,inner_sub_left,map_sub,inner_sub_right,h₄]
    ring
  change ‖⟪x.val,(S D).val⟫ - ⟪e,lift v (S D).val⟫‖ ≤ _
  rw [h₅,Real.norm_eq_abs]
  refine (abs_sub _ _).trans (((add_le_add_left (abs_add_le _ _) _).trans
    (add_le_add (add_le_add h₁ h₃) h₂)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
