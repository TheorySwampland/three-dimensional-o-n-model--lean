module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Opening
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! On a single measured shoulder, split the circular arc at a
variable angle. The pressure at an old arc point and the total ray
reading both increase when the far endpoint is extended. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

/-- The signed force of two tangent convex wings at the same radius. -/
def cut (S : Finset Sweep.Site → ℝ) (r L : ℝ) :=
  split (Arc.p S r L) r (Arc.c S r L) (stripCeiling S / 2)

/-- Average over the position of the common tangent, in log radius. -/
def read (S : Finset Sweep.Site → ℝ) (L t : ℝ) :=
  (∫ a in (0:ℝ)..L, cut S (exp t) L a) / L

variable {S : Finset Sweep.Site → ℝ} {M r L K : ℝ}
    (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hi : Fillet.UnitForce S (1/2)) (hr : 0 < r) (hl : L ∈ Ioc 0 (1/2:ℝ))

private theorem angle_small (hl : L ∈ Ioc 0 (1/2:ℝ)) : L < π :=
  by linarith only [pi_gt_three,hl.2]

include hf hr hl in
theorem arc_reflect (θ : ℝ) (hθ : θ ∈ Icc 0 L) :
    Arc.p S r L (L-θ) = Arc.p S r L θ :=
  sub_right_inj.mp (isolated_reflect hf hr ⟨hl.1,angle_small hl⟩ hθ)

include hs hf hi hr hl in
theorem cut_reflect (a : ℝ) (ha : a ∈ Icc 0 L) :
    cut S r L (L-a) = cut S r L a := by
  have he := Arc.project hf hi hr hl
  rw [← intervalIntegral.integral_of_le hl.1.le] at he
  exact (split_reflect hl.1 (angle_small hl) (Arc.integrable hs r L)
    (arc_reflect hf hr hl) he ha).symm

include hs hf hi hr hl in
theorem cut_total :
    (∫ a in (0:ℝ)..L, cut S r L a) =
      stripCeiling S / 2 * (2*tan (L/2)-L) -
        r * ∫ θ in (0:ℝ)..L, filletWeight L θ * Arc.p S r L θ := by
  have he := Arc.project hf hi hr hl
  rw [← intervalIntegral.integral_of_le hl.1.le] at he
  exact split_integral hl (Arc.integrable hs r L) (arc_reflect hf hr hl) he

include hs hf hi hr hl in
theorem cut_mono (hk : K ∈ Ioc 0 (1/2:ℝ)) (hlk : L ≤ K) (a : ℝ) (ha : a ∈ Icc 0 L) :
    cut S r L a ≤ cut S r K a := by
  apply split_mono hl ha (Arc.integrable hs r L)
    ((Arc.integrable hs r K).mono_set (Icc_subset_Icc_right hlk)) hr.le
    (Arc.ray_mono hs hf hi hr hl hk hlk)
  intro θ hθ
  have hm := left_antitone r hl.1 hlk (angle_small hk)
  have he := point_rise hr.le (angle_small hl) (show θ ∈ Icc 0 L from
    ⟨hθ.1,hθ.2.trans ha.2⟩)
  have he' := point_rise hr.le (angle_small hk) (show θ ∈ Icc 0 K from
    ⟨hθ.1,hθ.2.trans (ha.2.trans hlk)⟩)
  rw [Arc.p,Arc.p,he,he']
  exact TwoSided.pressure_antitone hs.submod hs.site (left_measurableSet _ _)
    (left_measurableSet _ _) hm _

include hs hf hi hr hl in
theorem cut_nonneg (a : ℝ) (ha : a ∈ Icc 0 L) : 0 ≤ cut S r L a := by
  rcases ha.1.eq_or_lt with h|h
  · simp [← h,cut,split,bend]
  have ht : a ∈ Ioc 0 (1/2:ℝ) := ⟨h,ha.2.trans hl.2⟩
  have he := cut_reflect hs hf hi hr ht a ⟨h.le,le_rfl⟩
  rw [sub_self] at he
  exact (show 0 = cut S r a a from (by rw [← he]; simp [cut,split,bend])).trans_le
    (cut_mono hs hf hi hr ht hl ha.2 a ⟨h.le,le_rfl⟩)

include hs hf hi in
theorem read_nonneg (hl : L ∈ Ioc 0 (1/2:ℝ)) (t : ℝ) : 0 ≤ read S L t :=
  div_nonneg (intervalIntegral.integral_nonneg hl.1.le
    (cut_nonneg hs hf hi (exp_pos t) hl)) hl.1.le

include hs hf hi in
theorem read_mono (t : ℝ) : MonotoneOn (fun L => read S L t) (Ioc 0 (1/2:ℝ)) :=
  fraction_mono (f := cut S (exp t))
    (fun _ hl => split_integrable hl.1.le (Arc.integrable hs _ _) _ _ _)
    (fun _ hl => cut_reflect hs hf hi (exp_pos t) hl)
    (fun _ hl _ hk => cut_mono hs hf hi (exp_pos t) hl hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
