module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the translation flux from a solenoidal velocity
that agrees with it near the second magnetic site and vanishes
near the first. All identities hold on the actual lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Real MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Discrete (Raw vector)
open Equator.Trace
open Rigid.Special.WallFilter
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {m : ℕ} {Z : Difference.Tensor} {w : Site}
    {U : Raw} {B u L : ℝ} {W : Discrete.Window 2}

private theorem shifted_clip (hu : 0 < u) (hR : 1 ≤ u*exp F.t)
    (hL : ‖F.position w‖ + 4*u ≤ L) (g : Site → ℝ) :
    (∑ z ∈ box (F.extent L), F.clip u (z-w) * g z) =
      ∑ z ∈ box (F.extent u), F.clip u z * g (w+z) := by
  have hs : F.extent u ≤ F.extent L :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [hu,hL,norm_nonneg (F.position w)] : u ≤ L)
      (exp_pos _).le) (by norm_num))
  have he : (∑ z ∈ box (F.extent u), F.clip u z * g z) =
      ∑ z ∈ box (F.extent L), F.clip u z * g z :=
    Finset.sum_subset (Critical.Cut.box_subset hs) fun z _ hz => by
      rw [(F.clip_cut hu).support z hz,zero_mul]
  have h := traceWeight_sum hu hR hL g
  simp only [traceWeight_split hu hL,sub_mul,Finset.sum_sub_distrib,he] at h
  exact sub_right_inj.mp h

def correctionField (F : Frame) (u : ℝ) (w : Site) (j : Fin 3) (y : Site) :=
  cut u (F.position (y-w)) * F.position w j

theorem velocity_eq (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : 0 < u) (hR : 1 ≤ u*exp F.t) (hL : ‖F.position w‖ + 4*u ≤ L)
    (hd : ∀ j, IsBoundedObservable (F.defect j)) :
    F.traceVelocity u w = -((exp F.t)^3)⁻¹ *
      ∑ j, ∑ y ∈ box (F.extent L), correctionField F u w j y *
        F.traceRatio w (QFTInfra.LatticeMaximalCorrelation.shift y (F.defect j)) := by
  rw [traceVelocity,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := shifted_clip hu hR hL (fun y => F.traceRatio w (QFTInfra.LatticeMaximalCorrelation.shift y (F.defect j)))
  simp only [traceRatio_shift hν (hd j)] at hs
  rw [translation,← neg_one_smul ℝ (Lattice.pair (F.extent u) (F.clip u) (F.defect j)),traceRatio_smul,traceRatio_pair _ _ _ _ (hd j),← hs]
  simp only [Finset.mul_sum,clip,correctionField]
  exact Finset.sum_congr rfl fun _ _ => by ring

def discrepancy (F : Frame) (W : Discrete.Window 2) (u : ℝ) (w : Site) (j : Fin 3) (y : Site) :=
  W.v ![0,w] j y - correctionField F u w j y

theorem gradient_difference (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : 0 < u) (hR : 1 ≤ u*exp F.t) (hL : ‖F.position w‖ + 4*u ≤ L)
    (hU : Construction.Mesh.Local F.ν U m B) (hV : F.V = vector (spacing F.t) U)
    (hv : ∀ i, IsBoundedObservable (F.V i)) (hd : ∀ i, IsBoundedObservable (F.defect i))
    (hw : Ward.Rigid (spacing F.t) W ![0,w] (box (F.extent L)))
    (hz : W.v ![0,w] = Ward.curl Z) :
    Tail.gradient F.ν (spacing F.t) U (fun _ => 0) W ![0,w] / divisor F w -
      F.traceVelocity u w =
      -((exp F.t)^3)⁻¹ * ∑ j, ∑ y ∈ box (F.extent L), discrepancy F W u w j y *
        F.traceRatio w (QFTInfra.LatticeMaximalCorrelation.shift y (F.defect j)) := by
  rw [gradient_ratio hν hU hV hv hd hw hz,velocity_eq hν hu hR hL hd]
  simp only [discrepancy,sub_mul,Finset.sum_sub_distrib,mul_sub]

structure LocalVelocity (F : Frame) (W : Discrete.Window 2) (u : ℝ) (w : Site) (B : ℝ) : Prop where
  first : ∀ j y, ‖F.position y‖ ≤ u → W.v ![0,w] j y = 0
  second : ∀ j y, ‖F.position (y-w)‖ ≤ u → W.v ![0,w] j y = F.position w j
  speed : ∀ j y, |W.v ![0,w] j y| ≤ B
  shift : ‖F.position w‖ ≤ B

theorem LocalVelocity.bound (h : LocalVelocity F W u w B) (j : Fin 3) (y : Site) :
    |discrepancy F W u w j y| ≤ 2*B := by
  have ht : |F.position w j| ≤ B := (show |F.position w j| ≤ ‖F.position w‖ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position w) j).trans h.shift
  rw [discrepancy,two_mul]
  refine (abs_sub ..).trans (add_le_add (h.speed j y) ?_)
  rw [correctionField,abs_mul,abs_of_nonneg (cut_mem ..).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_mem ..).2).trans ht

theorem LocalVelocity.away (h : LocalVelocity F W u w B) (hu : 0 < u)
    (hR : 128 ≤ u*exp F.t) (hw : 8*u ≤ ‖F.position w‖)
    {j : Fin 3} {y : Site} (hy : discrepancy F W u w j y ≠ 0) :
    let n := Count.inner (exp F.t) u
    10 * ((n:ℝ)+n) < ‖y‖ ∧ 10 * ((n:ℝ)+n) < ‖y-w‖ := by
  have h₁ : u < ‖F.position y‖ := by
    by_contra! ha
    have hb : 4*u ≤ ‖F.position (y-w)‖ := by
      rw [position_sub,norm_sub_rev]
      linarith only [ha,hw,hu,norm_le_norm_sub_add (F.position w) (F.position y)]
    exact hy (by rw [discrepancy,h.first _ _ ha,correctionField,cut_zero hu hb,zero_mul,sub_zero])
  have h₂ : u < ‖F.position (y-w)‖ := by
    by_contra! ha
    exact hy (by rw [discrepancy,h.second _ _ ha,correctionField,cut_one hu ha,one_mul,sub_self])
  rw [position_norm,lt_div_iff₀ (exp_pos _)] at h₁ h₂
  have h₃ := (Count.inner_bounds hR).2.1
  exact ⟨by linarith only [h₃,hR,h₁],by linarith only [h₃,hR,h₂]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
end
