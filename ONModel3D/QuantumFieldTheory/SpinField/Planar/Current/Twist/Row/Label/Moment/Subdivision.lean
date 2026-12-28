module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

/-! An integer subdivision chosen before the outer scale. At each
level there is room for a dyadic displacement, the protected pool,
and the additional separation needed by the two-site estimate.
The final partial cube is handled by restricting the clock. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian
open NonGaussian.Threshold (axial)
open NonGaussian.Relative (penalty)
open NonGaussian.Encounter (cube mem_cube)
open Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Jump (tile mem_tile)

structure Subdivision (m k : ℕ) where
  jump : ℕ
  guard : ℕ
  order : m ≤ jump
  positive : 1 ≤ jump
  large : 2 * penalty m ≤ (2:ℝ)^jump
  spread : 120 ≤ guard
  width : 72 ≤ k
  decrease : ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, Active ν →
    ∀ s : ℕ, 1 ≤ s → axial ν (guard*s) ≤ threshold m * axial ν (6*s)

variable {m k n t i : ℕ}

theorem subdivision (m : ℕ) (hk : 72 ≤ k) : Nonempty (Subdivision m k) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*penalty m) (by norm_num : (1:ℝ) < 2)
  obtain ⟨d,_,hd⟩ := Ratio.Window.drop (inv_pos.mpr (threshold_pos m))
  refine ⟨max j (m+1),max 120 (d*6),by omega,by omega,
    hj.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left ..)),le_max_left ..,hk,?_⟩
  intro ν hν s hs
  refine le_trans ?_ ((inv_mul_le_iff₀ (threshold_pos m)).mp (hd hν (6*s) (by omega)))
  apply hν.magnetic_order.antitone
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (le_max_right ..)

namespace Subdivision

variable (p : Subdivision m k)

def radix : ℕ := 2^p.jump
def half := (p.guard+4)*k*4
def enlargement := 2*p.half + 7*p.radix
def distance := p.radix * (2*(p.guard+4))
def lengthFactor := p.distance * k

def index (i : ℕ) := p.jump*i+2
def radius (i : ℕ) := k * 2^p.index i
def bound (i : ℕ) := p.guard * p.radius i
def mesh (i : ℕ) := p.radix^i * p.half

theorem radix_pos : 1 ≤ p.radix := one_le_pow₀ (by decide)

theorem radix_large : 2*penalty m ≤ p.radix := by
  simpa only [radix,Nat.cast_pow,Nat.cast_two] using p.large

theorem half_pos : 1 ≤ p.half := by
  have hk : 0 < k := by have := p.width;omega
  change 0 < (p.guard+4)*k*4
  positivity

theorem distance_pos : 4 ≤ p.distance := by
  have h := Nat.mul_le_mul_right (2*(p.guard+4)) p.radix_pos
  unfold distance
  omega

theorem index_two (i : ℕ) : 2 ≤ p.index i := Nat.le_add_left ..

theorem radius_pos (i : ℕ) : 1 ≤ p.radius i := by
  have hk : 1 ≤ k := by have := p.width;omega
  exact one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (by decide))

theorem mesh_eq (i : ℕ) : p.mesh i = p.bound i + 4*p.radius i := by
  simp only [mesh,bound,radius,half,index,radix,pow_add,pow_mul]
  ring

theorem side_mesh (i : ℕ) :
    side p.radix p.half (i+1) = p.distance * p.radius i := by
  rw [side_succ]
  change p.radix * (2*p.mesh i) = _
  rw [mesh_eq,distance,bound]
  ring

theorem side_index (i : ℕ) :
    side p.radix p.half (i+1) = p.lengthFactor * 2^p.index i := by
  rw [side_mesh,lengthFactor,radius,mul_assoc]

theorem root (t : ℕ) : ∃ n : ℕ, 6*t+1 ≤ side p.radix p.half n ∧
    ∀ i < n, side p.radix p.half i ≤ 6*t := by
  have hr : 1 < p.radix := one_lt_pow₀ (by decide) (by have := p.positive;omega)
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (6*t) hr
  have h : ∃ n, 6*t+1 ≤ side p.radix p.half n :=
    ⟨i,hi.trans_le (Nat.le_mul_of_pos_right _ (by have := p.half_pos;omega))⟩
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hi => Nat.le_of_not_gt (Nat.find_min h hi)⟩

theorem root_upper (ht : 1 ≤ t) (h : ∀ i < n, side p.radix p.half i ≤ 6*t) :
    side p.radix p.half n ≤ p.enlargement * t := by
  cases n with
  | zero =>
    rw [side,pow_zero,one_mul]
    exact (show 2*p.half ≤ p.enlargement by unfold enlargement;omega).trans
      (Nat.le_mul_of_pos_right _ ht)
  | succ n =>
    calc
      _ = p.radix * side p.radix p.half n := by rw [side,side,pow_succ'];ring
      _ ≤ p.radix * (6*t) := Nat.mul_le_mul_left _ (h n (Nat.lt_succ_self _))
      _ = (6*p.radix)*t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold enlargement;omega)

theorem radius_small (h : ∀ i < n, side p.radix p.half i ≤ 6*t) (hi : i < n) :
    4*p.radius i ≤ t := by
  have hh := h i hi
  have hd : 120*p.radius i ≤ p.bound i := Nat.mul_le_mul_right _ p.spread
  rw [side,show p.radix^i*(2*p.half) = 2*p.mesh i by unfold mesh;ring,p.mesh_eq] at hh
  omega

theorem level_eq (hi : i < n) :
    side p.radix p.half (i+1) * p.radix^(n-(i+1)) = side p.radix p.half n := by
  rw [side,side,mul_right_comm,← pow_add,Nat.add_sub_of_le hi]

theorem window (z : Site) (h : 6*t+1 ≤ side p.radix p.half n) :
    tile t z ⊆ cube (fun a => z a - (3*t:ℕ)) (side p.radix p.half n) := by
  intro x hx
  rw [mem_tile,box,Fintype.mem_piFinset] at hx
  refine mem_cube.mpr fun i => ?_
  have hi := hx i
  rw [Finset.mem_Icc,Pi.sub_apply] at hi
  omega

end Subdivision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! Choose the odd order after fixing the charge exponent. The marked
positions give cubic volume at every scale. All losses except the
charge profile and the volume have a bounded total power. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
variable {m : ℕ} {ρ b g A C w n Q R D T M : ℝ}

theorem choose_order (hh : ρ < 3) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ 38 ≤ (3-ρ)*m ∧ 4 ≤ (3-ρ)*((m-1:ℕ):ℝ) := by
  obtain ⟨i,hi⟩ := exists_nat_gt (38 / (3-ρ))
  have hp := sub_pos.mpr hh
  have ha := (div_lt_iff₀' hp).mp hi
  refine ⟨2*i+3,⟨i+1,by omega⟩,by omega,?_,?_⟩
  · exact ha.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : i ≤ 2*i+3)) hp.le)
  have hj := mul_le_mul_of_nonneg_left (by exact_mod_cast
    (by omega : i ≤ 2*i+3-1) : (i:ℝ) ≤ ((2*i+3-1:ℕ):ℝ)) hp.le
  linarith only [ha,hj]

theorem power_balance (hq : 1 ≤ Q) (hm : 38 ≤ (3-ρ)*m) :
    Q^38 * (Q^ρ)^m ≤ (Q^3)^m := by
  have hp := zero_lt_one.trans_le hq
  have hn : (38:ℝ)+ρ*m ≤ 3*m := by linarith only [hm]
  have he := Real.rpow_le_rpow_of_exponent_le hq hn
  rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_mul_natCast hp.le,
    Real.rpow_ofNat,Real.rpow_ofNat] at he
  exact he

private theorem volume_gain (hq : 1 ≤ Q) (hm : 38 ≤ (3-ρ)*m)
    (hd : 0 ≤ D) (hM : 0 ≤ M)
    (h : (b*A*Q^3)^m ≤ D^m*Q*(Q^ρ)^m*M^m) :
    Q^37 * (b*A)^m ≤ D^m*M^m := by
  have hp := zero_lt_one.trans_le hq
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Q^3)^m)
  calc
    _ = Q^37 * (b*A*Q^3)^m := by rw [mul_pow (b*A)];ring
    _ ≤ Q^37 * (D^m*Q*(Q^ρ)^m*M^m) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = D^m*M^m * (Q^38*(Q^ρ)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_balance hq hm) (by positivity)

def expenseFactor (m : ℕ) (C R D T : ℝ) :=
  4^m * 2 * constant m C * D^m * allowance m (4*R^4) * (1+T*(C+1))

private theorem spill (hq : 1 ≤ Q) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (h : w*g*n^2 ≤ T*Q^3) :
    1 + w*g*n^2*(C*Q^6+1) ≤ (1 + T*(C+1))*Q^9 := by
  have hp := zero_lt_one.trans_le hq
  have he : C*Q^6+1 ≤ (C+1)*Q^6 := by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (one_le_pow₀ hq)
  rw [add_mul 1,one_mul]
  refine add_le_add (one_le_pow₀ hq) ?_
  exact (mul_le_mul h he (by positivity) (by positivity)).trans_eq (by ring)

theorem loss_bound (hq : 1 ≤ Q) (hm : 38 ≤ (3-ρ)*m)
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hd : 0 ≤ D) (hM : 0 ≤ M) (hb : 0 ≤ b) (ha : 0 ≤ A)
    (h₁ : (b*A*Q^3)^m ≤ D^m*Q*(Q^ρ)^m*M^m)
    (h₂ : w*g*n^2 ≤ T*Q^3) :
    Q^4 * (4^m * loss m b g (C*Q^6) A w n (R*Q^3)) ≤ expenseFactor m C R D T * M^m := by
  let K := 4^m * 2 * constant m C * allowance m (4*R^4)
  have hk : 0 ≤ K := by
    have hm' := constant_nonneg m C
    unfold K allowance
    positivity
  have hp := zero_lt_one.trans_le hq
  calc
    _ = K * (Q^28 * (b*A)^m) * (1+w*g*n^2*(C*Q^6+1)) := by
      unfold K loss factor allowance constant
      rw [mul_pow b A]
      ring
    _ ≤ K * (Q^28 * (b*A)^m) * ((1+T*(C+1))*Q^9) :=
      mul_le_mul_of_nonneg_left (spill hq hc ht h₂) (by positivity)
    _ = K * (1+T*(C+1)) * (Q^37*(b*A)^m) := by ring
    _ ≤ K * (1+T*(C+1)) * (D^m*M^m) :=
      mul_le_mul_of_nonneg_left (volume_gain hq hm hd hM h₁) (by positivity)
    _ = _ := by unfold K expenseFactor;ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! Recover the ordinary prices at every subscale from the one record
at the outer integer radius. No record for the smaller cubes is used. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open MeasureTheory NonGaussian
open Qualification (amplitude)
open NonGaussian.Threshold (axial boxDensity)
open NearLeg (width)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open StatisticalMechanics.PhaseDiagram
open Jump (tile mem_tile tile_size tile_card)
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos
  mem_box_norm sub_mem_double_box)
open Finset

variable {β : Band} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ρ c Z u K F : ℝ} {t r s j M : ℕ} {z : Site}

theorem level_density (β : Band) (t : ℕ) :
    boxDensity (XY.freeState β) t = Weak.level β t ^ 2 :=
  (Weak.level_sq (in_band β.property) t).symm

theorem points (ht : 1 ≤ t) (z : Site) :
    (t:ℝ)^3 ≤ (tile t z).card ∧ ((tile t z).card:ℝ) ≤ 343 * (t:ℝ)^3 := by
  rw [tile_card]
  exact tile_size ht

theorem points_nonempty (ht : 1 ≤ t) (z : Site) : (tile t z).Nonempty := by
  have ht' : 0 < t := ht
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) (points ht z).1))

theorem axial_floor (h : Remote.Inner β c t) (hr : r ≤ 6*t) :
    c * Weak.level β t ^ 2 ≤ axial (XY.freeState β) r := by
  apply h
  rw [mem_box_norm,Pi.norm_single,Int.norm_eq_abs,Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr hr

theorem axial_ceiling (ht : 1 ≤ t) (hm : 0 < M) (h : t ≤ M*r) :
    axial (XY.freeState β) r ≤ pointDecayConstant * (M:ℝ)^3 * Weak.level β t ^ 2 := by
  rw [← level_density,axial]
  apply Ratio.Window.point_density (Active.band β) ht hm
  rw [Pi.norm_single,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h

private theorem ordinary_sum (hν : Active ν) (t : ℕ) (z x : Site) (hx : x ∈ tile t z) :
    (∑ y ∈ tile t z, twoPoint ν (x-y)) ≤ boxSum ν (6*t) := by
  unfold boxSum
  refine sum_le_sum_of_injOn (fun y => x-y)
    (fun _ _ _ _ he => sub_right_inj.mp he) ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => hν.twoPoint_nonneg _)
  refine image_subset_iff.mpr fun y hy => ?_
  have hh := sub_mem_double_box (mem_tile.mp hx) (mem_tile.mp hy)
  rw [sub_sub_sub_cancel_right,show 2*(3*t)=6*t by omega] at hh
  exact hh

theorem tariff_mean (ht : 1 ≤ t) (z : Site) (hc : 0 < c)
    (hu : c * Weak.level β t ^ 2 ≤ u)
    (hK : 36 * slidingConstant / c + 1 ≤ K) :
    (∑ x ∈ tile t z, ∑ y ∈ tile t z, twoPoint (XY.freeState β) (x-y)) ≤
      (K-1)*((tile t z).card:ℝ)^2*u := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hs := slidingConstant_pos
  have hν := Active.band β
  have he : boxSum (XY.freeState β) t = (t:ℝ)^3 * Weak.level β t ^ 2 := by
    rw [← level_density,boxDensity,mul_div_cancel₀ _ (by positivity)]
  have hn := (points ht z).1
  have hx : 36 * slidingConstant ≤ (K-1)*c := (div_le_iff₀ hc).mp (by linarith only [hK])
  have hk : 0 ≤ K-1 := le_trans (by positivity : 0 ≤ 36*slidingConstant/c)
    (by linarith only [hK])
  refine (sum_le_card_nsmul _ _ _ (ordinary_sum hν t z)).trans ?_
  rw [nsmul_eq_mul]
  have h := Ratio.Window.box_multiple hν ht (by decide : 0 < (6:ℕ))
  rw [he] at h
  calc
    _ ≤ (tile t z).card * (slidingConstant * (6:ℝ)^2 * ((t:ℝ)^3 * Weak.level β t ^ 2)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using h) (Nat.cast_nonneg _)
    _ = 36*slidingConstant * ((t:ℝ)^3 * ((tile t z).card * Weak.level β t ^ 2)) := by ring
    _ ≤ (K-1)*c * ((tile t z).card * ((tile t z).card * Weak.level β t ^ 2)) :=
      mul_le_mul hx (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity) (by positivity)
    _ = (K-1)*((tile t z).card:ℝ)^2 * (c * Weak.level β t ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

theorem width_at (hr : Charge.Regular (amplitude ν) (-ρ) F t)
    (hj : 2^j ≤ t) :
    width ν ρ j ≤ ((t:ℝ)/2^j)^ρ * (F * amplitude ν t) := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hj
  refine (Long.Range.dyadicWeight_le_weight ..).trans
    ((Long.Range.weight_le_iff (by positivity : 0 < (2:ℕ)^j)).mpr ?_)
  intro l hl hlj
  have he := (Long.Range.le_weight (amplitude ν) ρ hl (hlj.trans hj)).trans
    ((Long.Range.regular_iff_weight ht).mp hr)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ ((t:ℝ)/2^j)^ρ))
  rw [Nat.cast_pow,Nat.cast_two,← mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  rw [mul_comm ((t:ℝ)/2^j),div_mul_div_cancel₀ (by positivity)]

theorem quarter_at (hr : Charge.Regular (amplitude ν) (-ρ) F t)
    (hj : 2^j ≤ t) (hj' : 2 ≤ j) :
    amplitude ν (2^j/4) ≤ (4*((t:ℝ)/2^j))^ρ * (F * amplitude ν t) := by
  let r := (2:ℕ)^j/4
  have hl : 0 < r := Nat.div_pos ((by decide : 4 ≤ (2:ℕ)^2).trans
    (Nat.pow_le_pow_right (by decide) hj')) (by decide)
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hj
  have he : (2:ℕ)^j = 4*r :=
    (Nat.mul_div_cancel' (show 4 ∣ (2:ℕ)^j from
      pow_dvd_pow (2:ℕ) hj')).symm
  have hh : (4*((t:ℝ)/2^j)) = (t:ℝ)/r := by
    have he' : (2:ℝ)^j = 4*(r:ℝ) := by exact_mod_cast he
    rw [he']
    field_simp
  rw [hh]
  refine le_trans (hr r hl ((Nat.div_le_self _ _).trans hj)) ?_
  rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

/-! Constants for the dyadic interval, the Fourier words, and the
independent positions. All are fixed before the outer radius. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant)
open NonGaussian

variable {m k : ℕ} {p : Subdivision m k} {ρ F Z E c t : ℝ}

def magneticPrice (p : Subdivision m k) :=
  pointDecayConstant * (p.lengthFactor:ℝ)^3

structure Prices (p : Subdivision m k) (ρ F Z E c : ℝ) where
  charge : ℝ
  multiplier : ℝ
  cost : ℝ
  intervals : ℕ
  positive : 1 ≤ charge
  growth : 9*Z*F*(4*p.lengthFactor:ℝ)^ρ ≤ charge
  large : 343 ≤ multiplier
  square : 343^2 ≤ multiplier*c
  magnetic : 4*magneticPrice p ≤ multiplier
  decrease : Z*magneticPrice p ≤ multiplier*c
  base : 16^m ≤ cost
  price : E*multiplier^2 ≤ cost
  pair : 36*slidingConstant/c+1 ≤ cost
  range : magneticPrice p ≤ 2^intervals * c

theorem choose_prices (p : Subdivision m k) (ρ F Z E : ℝ) (hc : 0 < c) :
    Nonempty (Prices p ρ F Z E c) := by
  let B := max 1 (9*Z*F*(4*p.lengthFactor:ℝ)^ρ)
  let R := max (max 343 (343^2/c)) (max (4*magneticPrice p) (Z*magneticPrice p/c))
  let C := max (16^m) (max (E*R^2) (36*slidingConstant/c+1))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (magneticPrice p / c) (by norm_num : (1:ℝ)<2)
  refine ⟨B,R,C,j,le_max_left ..,le_max_right ..,
    (le_max_left ..).trans (le_max_left ..),?_,(le_max_left ..).trans (le_max_right ..),
    ?_,le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),(div_le_iff₀ hc).mp hj.le⟩
  · exact (div_le_iff₀ hc).mp ((le_max_right ..).trans (le_max_left ..))
  exact (div_le_iff₀ hc).mp ((le_max_right ..).trans (le_max_right ..))

namespace Prices

variable (a : Prices p ρ F Z E c)

def bins (j : ℕ) := a.intervals+3*p.jump*j

def supply := 8*(a.intervals+3*(p.jump:ℝ)+1)*(p.distance:ℝ)^3

def volumeUnit := a.charge * a.supply * (p.enlargement:ℝ)^3

def paymentFactor := expenseFactor m a.cost a.multiplier a.volumeUnit a.multiplier

theorem supply_nonneg : 0 ≤ a.supply := by unfold supply; positivity

theorem unit_nonneg : 0 ≤ a.volumeUnit :=
  mul_nonneg (mul_nonneg (zero_le_one.trans a.positive) a.supply_nonneg) (by positivity)

theorem cost_nonneg : 0 ≤ a.cost := le_trans (by positivity) a.base

theorem multiplier_one : 1 ≤ a.multiplier := le_trans (by norm_num) a.large

theorem interval_bound (j : ℕ) :
    magneticPrice p * ((p.radix:ℝ)^j)^3 ≤ 2^(a.bins j)*c := by
  have ht := mul_le_mul_of_nonneg_right a.range (by positivity : 0 ≤ ((p.radix:ℝ)^j)^3)
  refine ht.trans_eq ?_
  have he : ((p.radix:ℝ)^j)^3 = 2^(3*p.jump*j) := by
    rw [Subdivision.radix,Nat.cast_pow,Nat.cast_two,← pow_mul,← pow_mul,
      show p.jump*(j*3) = 3*p.jump*j by ring]
  rw [he,bins,pow_add]
  ring

theorem supply_bound (j : ℕ) :
    8*(a.bins j+1:ℝ)*(p.distance:ℝ)^3 ≤ a.supply * (2:ℝ)^j := by
  have hj : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hp : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have ht : (a.bins j+1:ℝ) ≤ (a.intervals+3*(p.jump:ℝ)+1)*2^j := by
    unfold bins
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) p.jump),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) a.intervals),hp]
  unfold supply
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8))
    (by positivity : 0 ≤ (p.distance:ℝ)^3)).trans_eq (by ring)

theorem decay (j : ℕ) : ((2:ℝ)^j)^m ≤ (p.radix:ℝ)^j := by
  rw [pow_right_comm,Subdivision.radix,Nat.cast_pow,Nat.cast_two]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) p.order) _

theorem mass_bound {N B d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (hn : 0 ≤ N)
    (j : ℕ) (h : d^3 * ((p.radix:ℝ)^j)^3 ≤ (p.enlargement:ℝ)^3 * N) :
    let Q := (p.radix:ℝ)^j
    let b := a.charge*Q^ρ*B
    let A := a.supply * 2^j*d^3
    (b*A*Q^3)^m ≤ a.volumeUnit^m*Q*(Q^ρ)^m*(N*B)^m := by
  intro Q b A
  have hq : 0 ≤ Q := by unfold Q;positivity
  have h₀ := a.supply_nonneg
  have h₁ := zero_le_one.trans a.positive
  have h₂ := a.unit_nonneg
  have h₃ : b*A*Q^3 ≤ a.volumeUnit * 2^j * Q^ρ * (N*B) := by
    calc
      _ = (a.charge*a.supply*2^j*Q^ρ*B) * (d^3*Q^3) := by unfold b A;ring
      _ ≤ (a.charge*a.supply*2^j*Q^ρ*B) * ((p.enlargement:ℝ)^3*N) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by unfold volumeUnit;ring
  refine (pow_le_pow_left₀ (by unfold b A;positivity) h₃ m).trans ?_
  rw [mul_pow,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (decay (p := p) j) (by positivity)) (by positivity)) (by positivity)

end Prices

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
