module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Direct
import Mathlib.Tactic.Ring

/-! Two positive end fields control the whole affine segment.
A hole shortens both fields and leaves the normalization
bound unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut_one)
open Equator.Quiet.Profile.Price (Hole Paid)
open Critical NonGaussian

structure Segment (F : Frame) (f g : Point 2 → ℝ) (B M : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  smooth : 0 < F.ρ
  base : CompactSource f
  direction : CompactSource g
  positive : ∀ t, |t| ≤ 1 → PositiveSource (affine f g t) B
  mass : ∀ t, |t| ≤ 1 → F.mass (affine f g t) ≤ M

def Avoids (F : Frame) (f g : Point 2 → ℝ) (q : Hole) : Prop :=
  ∀ z ∈ q.guard, ∀ x, dist (F.position z) x ≤ F.ρ + exp (-F.t) → f x = 0 ∧ g x = 0

variable {F : Frame} {f g : Point 2 → ℝ} {B M N r : ℝ} {p : Site} {q : Hole}
    {I : Finset Site} {Y : Observable}

theorem Segment.nonneg (h : Segment F f g B M) : 0 ≤ M :=
  zero_le_one.trans ((Frame.mass_one h.free h.smooth (compact h.base h.direction 1)
    (h.positive _ abs_one.le).nonneg).trans (h.mass _ abs_one.le))

theorem affine_blank (F : Frame) (f g : Point 2 → ℝ) (r : ℝ) (p : Site) (t : ℝ) :
    affine (F.blank r p f) (F.blank r p g) t = F.blank r p (affine f g t) := by
  funext x
  simp only [affine,Frame.blank,Frame.removed,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Segment.blank (h : Segment F f g B M) (r : ℝ) (p : Site) :
    Segment F (F.blank r p f) (F.blank r p g) B M := by
  refine ⟨h.free,h.smooth,h.base.sub (h.base.removed F r p),
    h.direction.sub (h.direction.removed F r p),fun t ht => ?_,fun t ht => ?_⟩
  · rw [affine_blank]
    exact (h.positive _ ht).blank _ _ _
  have hh := h.positive _ ht
  rw [affine_blank]
  exact (Frame.mass_mono h.free h.smooth (hh.blank F r p).toCompactSource hh.toCompactSource
    (hh.blank F r p).nonneg (Frame.blank_le hh.nonneg F r p)).trans (h.mass _ ht)

theorem avoids (h : F.Fits q r) (hr : 0 < r) (f g : Point 2 → ℝ) :
    Avoids F (F.blank r q.x f) (F.blank r q.x g) q := by
  intro z hz x hx
  have he : dist x (F.position q.x) ≤ r := by
    rw [dist_comm] at hx
    exact (dist_triangle _ (F.position z) _).trans
      ((add_le_add hx le_rfl).trans ((add_comm ..).le.trans (h.close hz)))
  rw [dist_eq_norm] at he
  simp only [Frame.blank,Frame.removed,Pi.sub_apply,cut_one hr he,mul_one,sub_self,and_self]

theorem Avoids.blank (h : Avoids F f g q) (r : ℝ) (p : Site) :
    Avoids F (F.blank r p f) (F.blank r p g) q := by
  intro z hz x hx
  obtain ⟨hf,hg⟩ := h z hz x hx
  simp only [Frame.blank,Frame.removed,Pi.sub_apply,hf,hg,zero_mul,sub_zero,and_self]

theorem Avoids.zero (h : Avoids F f g q) (hρ : 0 < F.ρ) (t : ℝ) :
    ∀ z ∈ q.guard, F.site (affine f g t) z = 0 := by
  intro z hz
  apply Frame.site_eq_zero hρ
  intro x hx
  obtain ⟨hf,hg⟩ := h z hz x hx
  simp [affine,hf,hg]

theorem raw_bound (h : Segment F f g B M) {t : ℝ} (ht : |t| ≤ 1)
    (hp : Paid I (F.site (affine f g t)) Y N) : |raw F (affine f g t) Y| ≤ N*M := by
  have ha := h.positive _ ht
  have hm := zero_lt_one.trans_le (Frame.mass_one h.free h.smooth ha.toCompactSource ha.nonneg)
  have he := Frame.paid_mean h.free h.smooth ha.toCompactSource ha.nonneg hp
  change |raw F (affine f g t) Y / F.mass (affine f g t)| ≤ N at he
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h.mass _ ht) hp.nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
