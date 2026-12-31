module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare physical radii with the two integer walls. All rounding
losses are uniform down to a fixed multiple of the mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Current.Lattice.Sector (box_real)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)

variable {F : Frame} {z : Site} {B r d w p C A u : ℝ} {k : ℕ}
    {P : Pricing F.ν B} {f : Point 2 → ℝ} {X : Observable}

theorem annulus_of_radius (hr : 128 ≤ r*exp F.t) (hz : ‖F.position z‖ ∈ Icc r (2*r)) :
    z ∈ Count.annulus (Count.inner (exp F.t) r) := by
  rw [position_norm,mem_Icc] at hz
  obtain ⟨_,hl,hu⟩ := Count.inner_bounds hr
  rw [Count.mem_annulus,box_real]
  push_cast
  exact ⟨by linarith only [hu,hr,(div_le_iff₀ (exp_pos _)).mp hz.2],
    by linarith only [hl,hr,(le_div_iff₀ (exp_pos _)).mp hz.1]⟩

theorem wall_ratio (hr : 128 ≤ r*exp F.t) (hu : r ≤ u) :
    let n := 4096*Count.inner (exp F.t) r
    let L := Count.inner (exp F.t) u
    1 ≤ L ∧ (n:ℝ)/L ≤ 8192*r/u := by
  intro n L
  have hr' : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hr) (exp_pos _).le
  have hu' := hr'.trans_le hu
  have ha := (Count.inner_bounds hr).2.1
  obtain ⟨hb,_,hc⟩ := Count.inner_bounds (hr.trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le))
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from hb)
  refine ⟨hb,(div_le_div_iff₀ hl hu').mpr ?_⟩
  dsimp only [n,L]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ha hu'.le,mul_le_mul_of_nonneg_right hc hr'.le]

theorem wall_room (hr : 128 ≤ r*exp F.t) (hk : 1 ≤ k) (hu : 8192*(k:ℝ)*r ≤ u) :
    k*(4096*Count.inner (exp F.t) r) ≤ Count.inner (exp F.t) u := by
  have hr' : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hr) (exp_pos _).le
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hru : r ≤ u := by linarith only [mul_le_mul_of_nonneg_right hk' hr'.le,hr',hu]
  have hu' := hr'.trans_le hru
  obtain ⟨hl,he⟩ := wall_ratio hr hru
  have hl' : 0 < (Count.inner (exp F.t) u:ℝ) := by exact_mod_cast hl
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,← div_le_one hl',mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (k:ℝ))).trans
    (by rw [← mul_div_assoc,div_le_one hu']; linarith only [hu])

theorem Ready.wall_transfer (h : F.Ready P w) (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : PositiveSource f B) (hr : 128 ≤ r*exp F.t) (hk : 1 ≤ k)
    (hw : 8192*(k:ℝ)*r ≤ w) (hwd : w ≤ d) (hd : 8*d ≤ 1)
    (hp : p ∈ Ico 0 (9/4)) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (4096*Count.inner (exp F.t) r) : Set Site))
    (ht : ∀ u ∈ Icc w d, let n := 4096*Count.inner (exp F.t) r
      let L := Count.inner (exp F.t) u
      k*n ≤ L → prediction X L ≤ C * ((n:ℝ)/L)^p * A) :
    |F.mean f (F.mask w 0 f X)| ≤
      (P.A + transferCost P.A P.C p)*(C * (8192*r/d)^p * A) := by
  have hr' : 0 < r := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hr) (exp_pos _).le
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hw' : r ≤ w := by linarith only [mul_le_mul_of_nonneg_right hk' hr'.le,hr',hw]
  have hd' := h.positive.trans_le hwd
  have hs' := dependsOn_box_mono ((Nat.le_mul_of_pos_left _ hk).trans (wall_room hr hk hw)) hs
  have hh : 0 ≤ C * (8192*r/d)^p * A := by positivity
  have ht' : ∀ u ∈ Icc w d, prediction X (Count.inner (exp F.t) u) ≤
      C * (8192*r/d)^p * A * (d/u)^p := by
    intro u hu
    have hu' := h.positive.trans_le hu.1
    refine (ht u hu (wall_room hr hk (hw.trans hu.1))).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (wall_ratio hr (hw'.trans hu.1)).2 hp.1) hC) hA).trans_eq ?_
    rw [show 8192*r/u = 8192*r/d*(d/u) by field_simp,mul_rpow (by positivity) (by positivity)]
    ring
  have he := h.paid_transfer hwd hd hf hx hs' 0 hp hh ht'
  rw [shift_zero] at he
  exact paid_mean hν h.smooth hf.toCompactSource hf.nonneg he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
