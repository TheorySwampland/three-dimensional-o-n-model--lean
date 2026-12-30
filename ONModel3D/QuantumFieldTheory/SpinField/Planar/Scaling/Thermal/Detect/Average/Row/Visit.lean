module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trial uses its own larger interior box for the mean estimate,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Row

section

variable {β : ℝ}

open Finset Scale
open NonGaussian.Threshold (axial axial_pos)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N}
    {W : Finset Site} (q : t.Visit W)

theorem fresh : q.trial ∉ q.interior := by
  intro h
  obtain ⟨a,ha,_,he⟩ := t.mem_record.mp (q.recorded h)
  exact (mem_filter.mp ha).2.1 (t.tag_index he).1

theorem long : 1 ≤ t.length q.i / 16 := by
  have h := q.trial_long
  have h₀ := radius_pos t.resolution.inner t.size.one (Grid.Past.height_nonneg t q.i)
  omega

theorem axial_trial :
    NonGaussian.Threshold.axial ν (t.length q.i / 16) ≤ t.C^2 * 32^2 * NonGaussian.Threshold.axial ν (t.length q.i) := by
  have hs := long q
  have hh := Nat.div_le_self (t.length q.i) 16
  have hl : (0:ℝ) < (t.length q.i / 16 : ℕ) := Nat.cast_pos.mpr hs
  have hu : (t.length q.i:ℝ) / (t.length q.i / 16 : ℕ) ≤ 32 :=
    (div_le_iff₀ hl).mpr (by exact_mod_cast (show t.length q.i ≤ 32*(t.length q.i/16) by omega))
  have hone := (one_le_div hl).mpr (Nat.cast_le.mpr hh)
  rw [← div_le_iff₀ (Row.axial_pos t.resolution.growth.free _)]
  refine (t.resolution.growth.magnetic_upper hs hh (length_le t q.active)).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hone
      (by linarith only [t.stop.pos] : 3/2-2*t.α ≤ 2)).trans ?_) (sq_nonneg _))
  rw [Real.rpow_two]
  exact pow_le_pow_left₀ (zero_le_one.trans hone) hu 2

theorem strength (t : Grid β ν R N) (i : ℕ) :
    t.strength i ^ 2 * NonGaussian.Threshold.axial ν (t.length i) = N^(-(sigma t.α (step t.J)/2)) := by
  rw [Grid.strength,trialWeight,div_pow,Scale.leg_sq t.resolution.growth.free]
  change _ / NonGaussian.Threshold.axial ν (t.length i) * _ = _
  rw [div_mul_cancel₀ _ (Row.axial_pos t.resolution.growth.free _).ne',Scale.omega,
    ← Real.rpow_mul_natCast t.size.base.le]
  push_cast
  ring_nf

theorem trial_mean (E : ℝ) :
    selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial q.trial ^ 2 ≤
      E^2 * t.C * (t.C^2 * 32^2) * N^(-(sigma t.α (step t.J)/2)) := by
  have hc := t.resolution.growth.constant_pos
  rw [selected,ite_eq_left rfl]
  refine (mean_square t.resolution.growth E (long q)
    ((Nat.div_le_self _ _).trans (length_le t q.active)) q.trial).trans ?_
  rw [← strength t q.i]
  change E^2 * t.C * (t.strength q.i ^ 2 * _) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (axial_trial q)
    (sq_nonneg _)) (by positivity : 0 ≤ E^2*t.C)).trans_eq (by ring)

theorem old_mean (E : ℝ) :
    (∑ j ∈ q.interior, selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial j ^ 2) ≤
      E^2 * t.C * ∑ a ∈ t.past q.ω q.z q.i q.b, t.strength (q.z a).val ^ 2 *
        NonGaussian.Threshold.axial ν (t.reopen q.i) := by
  have hc := t.resolution.growth.constant_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight q.recorded _)
    (by positivity : 0 ≤ E^2*t.C))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [selected,ite_eq_right (show j ≠ q.trial from fun he => fresh q (he ▸ hj))]
  exact mean_square t.resolution.growth E (t.reopen_pos q.space _) (reopen_le t q.active) j

end

section

variable {β : ℝ}

open Finset Scale StatisticalMechanics
open Trial.Magnetic.Joint (Copies Separated)
open Trial.Magnetic.Joint.Copy (b index label_eq)
open Trial.Substitute (remain limited_subset)
open Bridge (Limited tags)

variable {ν : State} {R : ℕ} {N X Z U P : ℝ} {t : Grid β ν R N}
    {W : Finset Site} (q : t.Visit W) {D : Finset White.Tag}

def inside (D : Finset White.Tag) := D.filter fun e => e.1 ∈ q.T

theorem separated (D : Finset White.Tag) : Trial.Magnetic.Joint.Separated q.T (inside q D) D q.interior q.A := by
  refine ⟨filter_subset _ _,filter_subset _ _,fun _ he => (mem_filter.mp he).2,
    fun _ hj => (mem_filter.mp hj).2,?_,?_⟩
  · intro e he hx
    exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hx⟩)
  intro j hj
  obtain ⟨ha,hne⟩ := mem_sdiff.mp hj
  have hs := q.outer_split ha (Subset.refl _)
  exact (subset_sdiff.mp (hs.resolve_left fun h => hne (mem_filter.mpr ⟨ha,h⟩))).2

theorem table (hx : 0 < X) (hl : Bridge.Limited D Z) (c : Trial.Magnetic.Joint.Copies X (inside q D) 1) :
    Row.Table (t.extent q.i) q.T (inside q D) X Z (Trial.Magnetic.Joint.Copy.b c) := by
  refine ⟨hx,Trial.Substitute.limited_subset hl (filter_subset _ _),(separated q D).white_in,
    t.inset_card _ _,fun e => ?_⟩
  exact ⟨Trial.Magnetic.Joint.Copy.index c e.val,(Trial.Magnetic.Joint.Copy.label_eq c e).symm⟩

theorem retained {Y₀ Y : Panel} (hl : Bridge.Limited (Bridge.tags Y₀ ∪ Bridge.tags Y) Z) :
    Bridge.Limited (Trial.Substitute.remain Y₀ Y q.cut) Z :=
  Trial.Substitute.limited_subset hl (filter_subset _ _)

theorem white_room {Y₀ Y : Panel}
    (c : Trial.Magnetic.Joint.Copies X (inside q (Trial.Substitute.remain Y₀ Y q.cut)) 1) {j : Trial.Magnetic.Tag}
    (hj : j ∈ c.labels) {x : Site} (hx : x ∈ j.2.1) :
    move x (box (t.reopen q.i)) ⊆ q.T \ q.Q := by
  obtain ⟨u,_,rfl⟩ := mem_map.mp hj
  rw [c.support] at hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp u.1.property
  rw [mem_singleton.mp hx]
  exact q.white_open h₂ (mem_filter.mp h₁).2

theorem count (p : t.Prepared U P) {o : Site} (hw : W ⊆ move o (box (2*R))) :
    ((insert q.trial q.interior).card:ℝ) ≤ N^4 := by
  have hh : q.interior.card ≤ (t.B W).card := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    simpa only [Fintype.card_coe] using card_le_univ q.stopped
  have hb : ((t.B W).card:ℝ) ≤ 343 * N^2 := by
    have hd : N^t.δ ≤ N^2 := by
      rw [← Real.rpow_natCast,Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith [t.size.upper])
    exact (t.size.candidates hw).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  rw [card_insert_of_notMem (fresh q),Nat.cast_add,Nat.cast_one]
  have hn := p.large
  have hn' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 343) hn 2
  nlinarith only [(Nat.cast_le (α := ℝ)).mpr hh,hb,hn',
    mul_le_mul_of_nonneg_right hn' (sq_nonneg N)]

end

section

variable {β : ℝ}

open Finset Scale
open Grid (separation)
open NonGaussian.Threshold (axial axial_nonneg)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N U P : ℝ} {t : Grid β ν R N} {W : Finset Site}

theorem slower (t : Grid β ν R N) : N^(-Grid.separation t.α) ≤ N^(-(margin t.α / 512)) := by
  apply Real.rpow_le_rpow_of_exponent_le t.size.one
  unfold Grid.separation
  linarith only [margin_pos t.stop.pos]

theorem omega_square (t : Grid β ν R N) :
    omega t.α (step t.J) N ^ 2 = N^(-(sigma t.α (step t.J)/2)) := by
  rw [Scale.omega,← Real.rpow_mul_natCast t.size.base.le]
  push_cast
  ring_nf

theorem fees (p : t.Prepared U P) (q : t.Visit W) :
    t.boundaryFee q.ω q.z q.i q.b ≤ N^(-(margin t.α/512)) ∧
    t.pairFee q.ω q.z q.i q.b ≤ N^(-(margin t.α/512)) := by
  have hh := p.past q.ω q.i q.active q.z q.sparse q.b (mem_inter.mpr ⟨q.selected,q.alive⟩)
  rw [common] at hh
  exact ⟨(le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)).trans hh,
    (le_add_of_nonneg_left (sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (Row.axial_nonneg t.resolution.growth.free _))).trans hh⟩

theorem old_weight (p : t.Prepared U P) (q : t.Visit W) :
    (∑ j ∈ q.interior, j.2.2^2 * NonGaussian.Threshold.axial ν (t.extent q.i)) ≤ 1 :=
  (weight q.recorded _).trans (p.old_extent q.active q.sparse
    (mem_inter.mpr ⟨q.selected,q.alive⟩))

theorem old_mean_rate (p : t.Prepared U P) (q : t.Visit W) (E K : ℝ) :
    (∑ j ∈ q.interior, selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial j ^ 2) ≤
      cost E t.C K * N^(-(margin t.α / 512)) := by
  have hh := p.old_reopen q.active q.sparse (mem_inter.mpr ⟨q.selected,q.alive⟩)
  have hc := t.resolution.growth.constant_pos
  have hn := t.size.base
  rw [common] at hh
  refine (old_mean q E).trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost_wall E t.C K) (by positivity)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Row
end
