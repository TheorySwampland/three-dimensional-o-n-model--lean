module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Cap.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Comparison
import Mathlib.Tactic.Linarith

/-! Compare a cap with the center at the same outer radius by translating its entire source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}

open Equator.Quiet.Sphere.Probe (mean)
open Equator.Quiet.Sphere.Probe.Box (weights axial axial_eq axial_limit)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Grid (loc coeff)
variable {Ω : Finset Site} {L : ℝ}


open Spot (mask mask_mem mask_one price price_pos)
open StatisticalMechanics

theorem loc_add (t : ℝ) (i k : Site) : loc t (i+k) = loc t i + loc t k := by
  funext j
  simp only [loc,samplePoint_inverseMesh,Pi.add_apply,Int.cast_add,mul_add]

theorem shifted (hb : Optics.Constants ν B) (g : Optics.Range E s) (hR : 0 < R)
    (hd : d ∈ Ioc (0:ℝ) (1/2)) (hr : 1 ≤ d*R) (hi : ‖loc t i‖ ≤ d) (k : Site) :
    let a := coeff ν t (front hb.free t g.pos.le hR)
    |Grid.shifted a i k-a k| ≤
      Grid.scale ν t * (price B E*d) * Grid.decay (Equator.Quiet.Profile.width t) k := by
  let x := loc t k
  let y := loc t (i+k)
  have hy : ‖y-x‖ ≤ d*(1+‖x‖) := by
    rw [show y-x = loc t i by unfold y x; rw [loc_add,add_sub_cancel_right]]
    exact hi.trans (le_mul_of_one_le_right hd.1.le (le_add_of_nonneg_right (norm_nonneg _)))
  have hmask : 12*d*(1+‖x‖) < 1 → mask R y = mask R x := by
    intro hh
    have he := (Spot.near hd.2 hy).2
    rw [mask_one hR (x := x),mask_one hR (x := y)] <;>
      apply le_of_mul_le_mul_left _ hd.1 <;>
      linarith only [hh,hr,hd.1,mul_le_mul_of_nonneg_left he hd.1.le,
        mul_nonneg hd.1.le (norm_nonneg x)]
  have hh : d ∈ Icc (0:ℝ) (1/2) := ⟨hd.1.le,hd.2⟩
  have hm := Spot.cutoff (mask_mem R y) (mask_mem R x) hh
    (show (1:ℝ) ∈ Icc 1 (1+d) from ⟨le_rfl,le_add_of_nonneg_right hd.1.le⟩) hmask
  have he := Spot.compare hb g hh hy t hm.1 hm.2
  simp only [one_pow,one_mul] at he
  change |Grid.scale ν t*front hb.free t g.pos.le hR y-Grid.scale ν t*front hb.free t g.pos.le hR x| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos (Grid.scale_pos ..),mul_assoc (Grid.scale ..)]
  apply mul_le_mul_of_nonneg_left _ (Grid.scale_pos ..).le
  rw [front_apply,front_apply,mul_comm (gain _ _ (chord s y)),mul_comm (gain _ _ (chord s x))]
  simpa only [x,Grid.loc_norm,Grid.decay,mask] using he

theorem cap_bound (hb : Optics.Constants ν B) (g : Optics.Range E s)
    {S : LatticeFamily} (hS : IsRawField S) (hR : 0 < R)
    (hd : d ∈ Ioc (0:ℝ) (1/2)) (hr : 1 ≤ d*R) (hL : side s ≤ L) (hl : 2 ≤ L*d)
    (hu : Grid.Comparison ν C) :
    let q := front hb.free t g.pos.le hR
    let f := Contract.cap hb.free t g.pos hL
    |mean (actual ν S t) q f - Contract.mass t f * Grid.raw hb.free t hR s| ≤
      Contract.mass t f * (C*(price B E*d)) := by
  intro q f
  have hq := front_window hb.free g.pos.le hR t
  have ha := Grid.compact hq.1 ν t
  have hp := Grid.coeff_nonneg hq ν t
  rw [Grid.raw,dite_eq_left g.pos]
  refine estimate hb.free hS hq (Contract.cap_window hb.free g.pos hL t) fun i hi => ?_
  have hx : ‖loc t i‖ ≤ d := by
    by_contra! he
    exact hi (Contract.cap_zero hb.free g.pos hL t
      (hl.trans_lt (mul_lt_mul_of_pos_left he (Contract.length_pos hL))))
  exact hu t (ha.shifted i) ha (fun j => hp (i+j)) hp
    (mul_nonneg (price_pos hb.price.1 g.one).le hd.1.le) (shifted hb g hR hd hr hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap
end
