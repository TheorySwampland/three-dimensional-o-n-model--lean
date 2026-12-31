module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Hemisphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Dilation

@[expose] public section
noncomputable section

/-! The great circle carrying the disk to the half plane exchanges
the two spherical coordinates normal to the equator and the
vertical cut. It preserves the time coordinate. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

open Critical Critical.Interaction Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (pole)
open Inversion (denominator denominator_pos)
open scoped ContDiff

def side (x : Point 2) := x 2 / denominator x

theorem side_smooth : ContDiff ℝ ∞ side :=
  (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).div (contDiff_const.add (Sphere.smooth_radius.div_const _))
    fun x => (denominator_pos x).ne'

theorem square (x : Point 2) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [radius,sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three]

theorem side_abs (x : Point 2) : |side x| ≤ 1 := by
  rw [side,abs_div,abs_of_pos (denominator_pos x),div_le_one (denominator_pos _),denominator,square]
  linarith only [sq_nonneg (|x 2|-2),sq_abs (x 2),sq_nonneg (x 0),sq_nonneg (x 1)]

theorem pole_radius : (√2 * 2)^2 = 4 + ‖pole 2‖^2 := by
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Complex.sq_norm,pole,Complex.normSq_mk]
  norm_num

theorem pole_dist (x : Point 2) :
    radius (x-planeLift (pole 2))^2 = 4 * (denominator x + x 2) := by
  rw [square,denominator,square]
  change (x 0 - 0)^2 + (x 1 - 0)^2 + (x 2 - -2)^2 = _
  ring

variable {x : Point 2}

theorem moved (hx : x ∈ future) :
    denominator (Disk.turn (pole 2) (√2*2) x) = Disk.factor (pole 2) (√2*2) x * denominator x := by
  have h := Disk.great_weight (-1) _ pole_radius x hx
  simp only [Sphere.weight,neg_neg,rpow_one,rpow_neg_one] at h
  change (denominator x) = _ * denominator _ at h
  rw [h,mul_inv_cancel_left₀ (Disk.factor_pos _ (Disk.circle_pos two_pos) hx).ne']

theorem across (hx : x ∈ future) :
    axis (Disk.turn (pole 2) (√2*2) x) = side x ∧ time (Disk.turn (pole 2) (√2*2) x) = time x := by
  let k := Disk.factor (pole 2) (√2*2) x
  have hk : 0 < k := Disk.factor_pos _ (Disk.circle_pos two_pos) hx
  have hh : k * (denominator x + x 2) = 2 := by
    have hp := sq_pos_of_pos (Disk.centre_pos (pole 2) hx)
    rw [pole_dist] at hp
    unfold k Disk.factor
    rw [pole_dist,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hd : 0 < denominator x + x 2 := by linarith only [hp]
    field_simp
    ring
  have he (y) : axis y = (2-denominator y)/denominator y := by
    rw [axis,denominator]
    ring
  constructor
  · rw [he,moved hx,side]
    change (2-k*denominator x)/(k*denominator x) = _
    field_simp [(denominator_pos x).ne']
    linarith only [hh]
  · rw [time,moved hx,time]
    change (k * (x 0 - 0) + 0)/(k * denominator x) = _
    rw [sub_zero,add_zero,mul_div_mul_left _ _ hk.ne']

def edge (d c s : ℝ) (x : Point 2) :=
  1 + cut s (side x) * cut s (-time x) * (bridge d c s (-side x) - 1)

theorem pulled (d c s T : ℝ) (hx : x ∈ future) :
    source d T (edge d c s) x =
      Disk.factor (pole 2) (√2*2) x ^ d * source d T (rim d c s) (Disk.turn (pole 2) (√2*2) x) := by
  rw [source,source,rim,band,edge,(across hx).1,(across hx).2,Disk.great_weight _ _ pole_radius x hx]
  ring

theorem edge_bound {d c κ : ℝ} (hd : 0 ≤ d) (hk : κ < 1) (hc : |c| ≤ κ) (s : ℝ) :
    Bound d κ (edge d c s) := by
  refine ⟨contDiff_const.add ((((cut_smooth s).comp side_smooth).mul
    ((cut_smooth s).comp time_smooth.neg)).mul ((bridge_smooth (hc.trans_lt hk) side_smooth.neg
      (fun x => (abs_neg _).trans_le (side_abs x)) d s).sub contDiff_const)),fun x => ?_⟩
  have h₁ := cut_range s (side x)
  have h₂ := cut_range s (-time x)
  exact mix_bounds hd ((abs_nonneg _).trans hc) hk ⟨mul_nonneg h₁.1 h₂.1,
    (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (one_mul _)⟩
    (bridge_bounds hd hk hc s ((abs_neg _).trans_le (side_abs x)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

/-! Move a magnetic vector and its vacuum-relative entropy from
the physical disk to the wedge by the same implementing motion. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

open Critical Critical.Interaction MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open UniqueCFT.Modular.Inclusion (Ground)
open Disk (pole toDisk circle_pos)

variable {Q : FieldLaw 2} {Δ c A B T s l κ : ℝ}
    {F G : Point 2 → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hu hΔ in
theorem move (hF : Upper (3-Δ) A F) (hG : Upper (3-Δ) B G)
    (he : ∀ x ∈ future, G x = Disk.factor (pole 2) (√2*2) x ^ (3-Δ) * F (Disk.turn (pole 2) (√2*2) x))
    (hX : DensityReads hu (future.indicator F) X) (hY : DensityReads hu (future.indicator G) Y)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure) :
    toDisk hd hc hm two_pos (fieldSource hx) = fieldSource hy := by
  have h := Disk.transfer hd hc hm hu hΔ (pole 2) (circle_pos two_pos) hF hG he hX hY
  have hh : toDisk hd hc hm two_pos (expVector hx) = expVector hy :=
    h.project (f := fun x => (Real.exp x : ℂ)) (by fun_prop) (lift_ae hx) (lift_ae hy)
  have hn : ‖expVector hx‖ = ‖expVector hy‖ := by
    rw [← hh,LinearIsometryEquiv.norm_map]
  rw [fieldSource,fieldSource,map_smul,hh,hn]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Ground H} {J : space Q →ₗᵢ[ℂ] H}
    {hd hc hm}

theorem cost_of_transfer (hM : Disk.Covers hd hc hm M J) :
    cost hu M J F = Reference.price (M.net.cut 0) M.vacuum
      (J (toDisk hd hc hm two_pos (vector hu F))) := by
  obtain ⟨u,hΩ,hm',hj⟩ := hM.inverse two_pos
  exact Near.transport hm' (hj _) hΩ

theorem cost_edge (hM : Disk.Covers hd hc hm M J)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ' : Δ ∈ Ioo (0:ℝ) 1)
    (hT : 0 < T) (hk : κ < 1) (hl : |l| ≤ κ)
    (hY : DensityReads hu (future.indicator (source (3-Δ) T (edge (3-Δ) l s))) Y)
    (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure) :
    cost hu M J (source (3-Δ) T (rim (3-Δ) l s)) =
      Reference.price (M.net.cut 0) M.vacuum (J (fieldSource hy)) := by
  have hd' : 0 ≤ 3-Δ := by linarith only [hΔ'.2]
  have hf := (rim_bound hd' hk hl s).upper hT.le le_rfl hk
  have hg := (edge_bound hd' hk hl s).upper hT.le le_rfl hk
  have ha := mul_pos (rpow_pos_of_pos (sub_pos.mpr hk) (-(3-Δ))) hT
  obtain ⟨X,hx,hX,he⟩ := vector_spec hu hΔ' hr hf ha
  have hh := Rim.move hd hc hm hu ⟨hΔ'.1,by linarith only [hΔ'.2]⟩ hf hg
    (fun _ => pulled _ _ _ _) hX hY hx hy
  rw [cost_of_transfer hu hM,he,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim
end
