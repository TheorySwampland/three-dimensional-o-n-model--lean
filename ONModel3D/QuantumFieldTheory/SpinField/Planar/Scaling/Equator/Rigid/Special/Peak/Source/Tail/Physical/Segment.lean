module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Middle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the physical direction by a single constant for the entire angular chart. The perturbed field lies between zero and twice the original field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Lattice (ChartData chartDecay chartDecay_pos)
open Source.Insertion (driveTest)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Physical

variable {W : Lattice.Window} {U : ℝ} {dω : Point 2 → ℝ}

def scale (C : ℝ) := (2*C^2)⁻¹

def variation (F : Frame) (W : Lattice.Window) (C : ℝ) (ω dω : Point 2 → ℝ) :=
  (2*scale C) • driveTest F (F.source (cut W.f) ω) ω dω

def trial (F : Frame) (W : Lattice.Window) (C : ℝ) (ω dω : Point 2 → ℝ) (t : ℝ) :=
  affine (F.source (cut W.f) ω) (variation F W C ω dω) t

def Mass (F : Frame) (W : Lattice.Window) (B U : ℝ) :=
  ∀ f : Point 2 → ℝ, PositiveSource f B → Band.Thin B f →
    (∀ p, 4*W.f ≤ ‖p‖ → f p = 0) → F.mass f ≤ U

structure Arc (F : Frame) (W : Lattice.Window) (M C r : ℝ) (ω dω : Point 2 → ℝ) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  data : ChartData F W M C r ω dω
  unit : 1 ≤ C
  radius : 0 < W.f
  length : Continuous ω
  probe : Continuous dω

namespace Arc

variable (h : Arc F W M C r ω dω)
include h

theorem compact : CompactSource (variation F W C ω dω) := by
  have hh := Source.Insertion.source_curve h.free (cut_smooth W.f).continuous
    (cut_compact h.radius) h.length h.probe
  let g := driveTest F (F.source (cut W.f) ω) ω dω
  have hi : Integrable g := by simpa only [zero_smul,add_zero] using (hh.integrated 0).2
  have hc : HasCompactSupport g := by
    obtain ⟨K,hK,hk⟩ := hh.compact
    refine HasCompactSupport.of_support_subset_isCompact hK fun y hy => by
      by_contra he
      exact hy (by simpa only [zero_smul,add_zero] using (hk 0 y he).2)
  exact ⟨hi.smul _,hc.smul_left (f := fun _ => 2*scale C)⟩

theorem size (ht : |t| ≤ 1) (y : Point 2) :
    trial F W C ω dω t y ∈ Icc 0 (2*F.source (cut W.f) ω y) := by
  let f := F.source (cut W.f) ω
  have hf : 0 ≤ f y := (h.data.source.range y).1
  have hc := zero_lt_one.trans_le h.unit
  have he : |t * variation F W C ω dω y| ≤ f y := by
    simp only [variation,Pi.smul_apply,smul_eq_mul,driveTest,Pi.mul_apply,
      Source.Insertion.drive,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ 2*scale C by
        unfold scale; positivity),abs_of_nonneg (h.data.source.range y).1]
    have hi := h.data.drive_le y
    rw [abs_mul] at hi
    refine (mul_le_of_le_one_left (by unfold scale; have := (h.data.source.range y).1; positivity) ht).trans ?_
    rw [mul_right_comm _ (F.source _ _ _),← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 2*scale C by unfold scale; positivity)) hf).trans_eq ?_
    unfold scale f
    field_simp
  change f y + t*variation F W C ω dω y ∈ Icc 0 (2*f y)
  rw [abs_le] at he
  constructor <;> linarith only [he.1,he.2]

theorem thin (ht : |t| ≤ 1) : Band.Thin (2*C) (trial F W C ω dω t) := by
  intro y
  rw [mul_assoc]
  exact (h.size ht y).2.trans (mul_le_mul_of_nonneg_left (h.data.decay y) (by norm_num))

theorem positive (ht : |t| ≤ 1) (hb : 2*C ≤ B) :
    PositiveSource (trial F W C ω dω t) B := by
  refine ⟨Expansion.compact h.data.source.toCompactSource h.compact _,fun y => ?_⟩
  exact ⟨(h.size ht y).1,(h.size ht y).2.trans
    ((mul_le_mul_of_nonneg_left (h.data.source.range y).2 (by norm_num)).trans hb)⟩

theorem mass (ht : |t| ≤ 1) (hb : 2*C ≤ B) (hm : Mass F W B U) :
    F.mass (trial F W C ω dω t) ≤ U := by
  refine hm _ (h.positive ht hb) (fun y => (h.thin ht y).trans
    (mul_le_mul_of_nonneg_right hb (chartDecay_pos y).le)) ?_
  intro y hy
  have he := h.size ht y
  simp only [Frame.source,cut_zero h.radius hy,zero_mul,mul_zero] at he
  exact le_antisymm he.2 he.1

end Arc

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
