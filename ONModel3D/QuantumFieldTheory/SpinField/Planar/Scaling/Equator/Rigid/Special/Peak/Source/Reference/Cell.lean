module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Write the exact axial trace sum as a signed integral over
half-open cells. Subtraction of two outer cutoffs leaves only
the distant part of the reference word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

open Source.Lattice (siteAt cell_change)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (cut_mem)

variable {s R L C r P a c M u v q : ℝ} {k N : ℕ} {F : Frame}

def mask (F : Frame) (u : ℝ) (w z : Site) :=
  1 - cut u (F.position z) - cut u (F.position z - F.position w)

def density (F : Frame) (L u : ℝ) (w z : Site) :=
  cut L (F.position z) * mask F u w z * F.traceTerm w z

theorem mask_le (F : Frame) (u : ℝ) (w z : Site) : |mask F u w z| ≤ 1 := by
  have ha := cut_mem u (F.position z)
  have hb := cut_mem u (F.position z - F.position w)
  rw [mask, abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem cell (F : Frame) (hL : 0 < L) (u : ℝ) (w : Site) :
    Integrable (fun x => density F L u w (siteAt F x)) ∧
      (∫ x, density F L u w (siteAt F x)) = F.traceSum L u w := by
  have hz (z) (h : z ∉ box (F.extent L)) : density F L u w z = 0 := by
    have he := (F.clip_cut hL).support z h
    rw [Frame.clip] at he
    have ha := (mul_eq_zero.mp he).resolve_right (by positivity)
    rw [density, ha, zero_mul, zero_mul]
  obtain ⟨hi, he⟩ := cell_change F _ _ hz
  refine ⟨hi, he.trans (Finset.sum_congr rfl fun z _ => ?_)⟩
  unfold density mask Frame.traceWeight Frame.clip
  ring

theorem difference (hC : 0 < C) (hk : 0 < k) (hN : 64 ≤ N) (hq : 1 < q)
    (h : Remote F.ν k N q C) (ht : threshold N s ≤ F.t)
    (hR : minimum k s ≤ R) (hL : R ≤ L) (hu : L ≤ exp (c*M))
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hP : 0 ≤ P) (ha : 0 < a)
    (hf : Primitive F.ν F.V (exp F.t) M c P r a F.A)
    (hv : |v| ≤ 1) (u : ℝ) (x : Point 2) :
    |density F L u (F.tracePoint s v) (siteAt F x) -
      density F R u (F.tracePoint s v) (siteAt F x)| ≤
        cost C s * P * a * R^(-(1/4:ℝ)) * decay x := by
  let z := siteAt F x
  rw [density, density, ← sub_mul, ← sub_mul, abs_mul, abs_mul]
  by_cases he : cut L (F.position z) = cut R (F.position z)
  · rw [he, sub_self, abs_zero, zero_mul, zero_mul]
    have hc := cost_pos hC s
    have hp := (minimum_pos k s).trans_le hR
    have hd := decay_nonneg x
    positivity
  have hl := cut_mem L (F.position z)
  have hh := cut_mem R (F.position z)
  have hc : |cut L (F.position z) - cut R (F.position z)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hl.1,hl.2,hh.1,hh.2]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) hc).trans
    (mask_le ..))).trans ?_
  exact point hC hk hN hq h ht hR hL hu hr hP ha hf hv he

def allowance (C s : ℝ) := cost C s * ((∫ x, decay x) + 1)

theorem allowance_pos (hC : 0 < C) (s : ℝ) : 0 < allowance C s :=
  mul_pos (cost_pos hC _) (add_pos_of_nonneg_of_pos (integral_nonneg decay_nonneg) one_pos)

theorem sum_tail (hC : 0 < C) (hk : 0 < k) (hN : 64 ≤ N) (hq : 1 < q)
    (h : Remote F.ν k N q C) (ht : threshold N s ≤ F.t)
    (hR : minimum k s ≤ R) (hL : R ≤ L) (hu : L ≤ exp (c*M))
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hP : 0 ≤ P) (ha : 0 < a)
    (hf : Primitive F.ν F.V (exp F.t) M c P r a F.A)
    (hv : |v| ≤ 1) (u : ℝ) :
    |F.traceSum L u (F.tracePoint s v) - F.traceSum R u (F.tracePoint s v)| ≤
      allowance C s * P * a * R^(-(1/4:ℝ)) := by
  have hp := (minimum_pos k s).trans_le hR
  obtain ⟨hi, he⟩ := cell F (hp.trans_le hL) u (F.tracePoint s v)
  obtain ⟨hj, hj'⟩ := cell F hp u (F.tracePoint s v)
  rw [← he, ← hj', ← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (decay_integrable.const_mul
    (cost C s * P * a * R^(-(1/4:ℝ)))) (.of_forall fun x =>
      (Real.norm_eq_abs _).le.trans (difference hC hk hN hq h ht hR hL hu hr hP ha hf hv u x))).trans ?_
  rw [integral_const_mul]
  have hc := cost_pos hC s
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ cost C s * P * a * R^(-(1/4:ℝ)))).trans_eq (by unfold allowance; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Reference
end
