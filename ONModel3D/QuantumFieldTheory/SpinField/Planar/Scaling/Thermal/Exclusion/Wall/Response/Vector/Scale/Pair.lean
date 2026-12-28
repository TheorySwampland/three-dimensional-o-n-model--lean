module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale.Separator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Moment

/-! Use the two endpoint estimate at the critical temperature in
the middle. Both endpoint factors are controlled by the box sum
in the original row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale

open Critical Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_one)
open Stress.Fixed.Construction.WallGate (region mem_region region_mono region_union
  region_disjoint)
open Stress.Fixed.Construction.WallGate.Thin (mem_move_iff)
open Stress.Fixed.Construction.WallGate.Thin.Power (shell shell_norm mem_shell series
  moment_identify)
open Ring.Patch (fixed τ oneRoot root)
open Length.Weak (level level_pos)

variable {β H σ C K : ℝ} {r N : ℕ}

open Stress.Fixed.Construction.WallGate

def ends (x : Site) (r : ℕ) : Finset Site := {x} ∪ shell x r

theorem inside (x : Site) (r : ℕ) : ends x r ⊆ move x (box r) := by
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · rw [Finset.mem_singleton.mp h,mem_move_iff,sub_self]
    exact mem_box_norm.mpr (by simp)
  exact (mem_shell.mp h).1

variable {x y : Site}

theorem across (hd : 2*(r:ℝ) < dist x y) (z : Site) (hz : z ∈ ends x r) :
    (r:ℝ) < ‖z-y‖ := by
  have ht := dist_triangle x z y
  rw [dist_comm x z,dist_eq_norm z x,dist_eq_norm z y] at ht
  linarith only [hd,ht,mem_box_norm.mp (mem_move_iff.mp (inside x r hz))]

theorem disjoint (hd : 2*(r:ℝ) < dist x y) : Disjoint (ends x r) (ends y r) :=
  Finset.disjoint_left.mpr fun z hz hz' =>
    (across hd z hz).not_ge (mem_box_norm.mp (mem_move_iff.mp (inside y r hz')))

theorem center (x : Site) (r : ℕ) : x ∈ ends x r :=
  Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem Arm.both (h : Arm H) (hH : 0 < H) (hb : β ∈ Set.Ioc 0 betaChi)
    (x y : ↥(box N)) (hr : 1 ≤ r) (hd : 2*(r:ℝ) < dist x.val y.val) :
    response (freeGraph hb.1.le (box N)) 1 x y ≤ (H * level β r)^2 *
      Thin.wire (box N) (ends y.val r) (ends x.val r) := by
  have hd' : 2*(r:ℝ) < dist y.val x.val := by rwa [dist_comm]
  have he : x ≠ y := fun e => by rw [e,dist_self] at hd; exact hd.not_ge (by positivity)
  have hx (z : Site) (hz : z ∈ ({y.val} : Finset Site)) : (r:ℝ) < ‖z-x.val‖ := by
    rw [Finset.mem_singleton.mp hz]
    exact across hd' _ (center _ _)
  have hu : response (freeGraph hb.1.le (box N)) 1 x y ≤ wire hb.1.le N {x.val} {y.val} := by
    rw [wire,region_single,region_single]
    exact pair _ x y he
  have hv := hu.trans (h.split hb x hr hx)
  have hdis : Disjoint (ends x.val r) {y.val} :=
    (disjoint hd).mono_right (Finset.singleton_subset_iff.mpr (center _ _))
  change _ ≤ H * level β r * wire hb.1.le N (ends x.val r) {y.val} at hv
  rw [wire_comm _ _ hdis] at hv
  have hp := (mul_pos hH (level_pos hb hr)).le
  rw [sq,mul_assoc]
  exact hv.trans (mul_le_mul_of_nonneg_left ((h.split hb y hr (across hd)).trans
    (mul_le_mul_of_nonneg_left (wire_le hb N _ _) hp)) hp)

theorem crossing (hp : Thin.PowerCross σ C K) (hr : 1 ≤ r) (hd : 2*(r:ℝ) < dist x y)
    (hd' : K*r ≤ dist x y) (Ω : Finset Site) :
    Thin.wire Ω (ends y r) (ends x r) ≤ 16*C * (((r:ℝ)/dist x y)^σ)^2 := by
  have he : K * max (r:ℝ) r ≤ dist y x := by rw [dist_comm,max_self]; exact hd'
  have hu := hp r r hr hr y x he Ω _ _ (inside _ _) (inside _ _)
  rw [dist_comm y x] at hu
  rcases le_or_gt (C * ((r:ℝ)/dist x y)^σ * ((r:ℝ)/dist x y)^σ) (1/8) with hc|hc
  · exact (Thin.wire_le (disjoint hd).symm hu hc).trans_eq (by ring)
  exact (Thin.wire_le_one ..).trans (by linarith only [hc])

theorem twoPoint (h : Arm H) (hH : 0 < H) (hp : Thin.PowerCross σ C K)
    (hb : β ∈ Set.Ioc 0 betaChi) (hr : 1 ≤ r) (hd : 2*(r:ℝ) < dist x y)
    (hd' : K*r ≤ dist x y) :
    spinTwoPoint (XY.freeState β) (y-x) ≤
      (H * level β r)^2 * (16*C * (((r:ℝ)/dist x y)^σ)^2) := by
  apply le_of_tendsto (NonGaussian.Bridge.tendsto_freeResponse hb.1.le eventually_subset_box x y)
  filter_upwards [eventually_subset_box {x,y}] with N hN
  have he : x ∈ box N ∧ y ∈ box N :=
    ⟨hN (by simp : x ∈ ({x,y} : Finset Site)), hN (by simp : y ∈ ({x,y} : Finset Site))⟩
  rw [NonGaussian.Bridge.freeResponse,dite_eq_left he]
  exact (h.both hH hb ⟨x,he.1⟩ ⟨y,he.2⟩ hr hd).trans
    (mul_le_mul_of_nonneg_left (crossing hp hr hd hd' _) (sq_nonneg _))

/-- Only the critical pin estimate is needed. The normalization on
the right is the variance density of the given temperature. -/
theorem axial (ht : Current.BoundedTwist) :
    ∃ δ C K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 1 ≤ K ∧
      ∀ β ∈ Set.Ioc 0 betaChi, ∀ r R : ℕ, 1 ≤ r → K*r ≤ R →
        Critical.Drop.axial (XY.freeState β) R ≤
          C * ((r:ℝ)/R)^(1+δ) * (Length.X β r / (r:ℝ)^3) := by
  obtain ⟨H,hH,h⟩ := Length.Weak.remote_of_boundedTwist ht
  obtain ⟨σ,C,K,hσ,hC,hK,_,hp⟩ := Thin.power ht
  have hH₀ := zero_lt_one.trans_le hH
  let δ := min (2*σ-1) 1
  have hδ : 0 < δ := lt_min (by linarith only [hσ]) one_pos
  refine ⟨δ,H^2*(16*C),K+3,hδ,min_le_right ..,by positivity,by linarith only [hK],?_⟩
  intro β hb r R hr hR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hd : 2*(r:ℝ) < R := by nlinarith only [hK,hr',hR]
  have hR' : (0:ℝ) < R := by linarith only [hr',hd]
  have hd' : K*r ≤ R := by linarith only [hr',hR]
  let y : Site := Pi.single 0 (R:ℤ)
  have hy : dist (0 : Site) y = R := by simp [y,Pi.norm_single]
  have he := twoPoint (x := 0) (y := y) h hH₀ hp hb hr (by rwa [hy]) (by rwa [hy])
  rw [sub_zero,hy,mul_pow,Length.Weak.level_sq hb] at he
  have hd'' : (r:ℝ)/R ≤ 1 := (div_le_one hR').mpr (by linarith only [hr',hd])
  have hpow : (((r:ℝ)/R)^σ)^2 ≤ ((r:ℝ)/R)^(1+δ) := by
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_two]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hd''
      (by linarith only [show δ ≤ 2*σ-1 from min_le_left ..])
  have hX := Length.positive hb r
  exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
    (by positivity)) (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Scale
end
