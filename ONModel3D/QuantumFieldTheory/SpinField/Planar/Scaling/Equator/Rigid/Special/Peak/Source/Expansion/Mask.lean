module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed scalar aperture suppresses the same region of
the unperturbed source and its affine variation. For two
separated apertures the operations can be applied in sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource cut_zero)
open Equator.Quiet.Profile.Price (Hole)

variable {F : Frame} {f : Point 2 → ℝ} {p z : Site} {r s : ℝ}

theorem remove (hρ : 0 < F.ρ) (hf : CompactSource f) (r : ℝ) (p : Site) (X : Observable) :
    raw F f (F.mask r p f X) = raw F (F.blank r p f) X := by
  have hn (g : Point 2 → ℝ) (σ) : F.field (-g) σ = -F.field g σ := by
    simp only [Frame.field,Pi.neg_apply,neg_mul,integral_neg]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Frame.mask,Frame.weight,Frame.blank,Pi.mul_apply,hn,
    Frame.field_sub hρ hf.integrable (hf.removed F r p).integrable,Pi.sub_apply,
    mul_assoc,← exp_add]
  rw [sub_eq_neg_add]

theorem remove_left (hρ : 0 < F.ρ) (hf : CompactSource f) (r : ℝ) (p : Site)
    (X Y : Observable) :
    raw F f (F.mask r p f X * Y) = raw F (F.blank r p f) (X*Y) := by
  rw [← remove hρ hf,Frame.mask,Frame.mask,mul_right_comm]

theorem remove_two (hρ : 0 < F.ρ) (hf : CompactSource f) (hr : 0 < r) (hs : 0 < s)
    (hh : 4*r + 4*s ≤ dist (F.position p) (F.position z)) (X Y : Observable) :
    raw F f (F.mask r p f X * F.mask s z f Y) =
      raw F (F.blank s z (F.blank r p f)) (X*Y) := by
  have he : F.mask s z f Y = F.mask s z (F.blank r p f) Y := by
    have h₀ : F.removed s z f = F.removed s z (F.blank r p f) := by
      funext x
      have hd := hh.trans (dist_triangle _ x _)
      rw [dist_comm (F.position p),dist_eq_norm x (F.position p),
        dist_eq_norm x (F.position z)] at hd
      rcases le_or_gt (4*r) ‖x-F.position p‖ with h|h
      · simp [Frame.blank,Frame.removed,cut_zero hr h]
      have hk : 4*s ≤ ‖x-F.position z‖ := by linarith only [hd,h]
      simp [Frame.removed,cut_zero hs hk]
    rw [Frame.mask,Frame.mask,h₀]
  rw [remove_left hρ hf,he,mul_comm X,remove_left (f := F.blank r p f) hρ (hf.sub (hf.removed F r p)),mul_comm Y]

theorem apart {q : Hole} (h : F.Fits q r) (hρ : 0 < F.ρ)
    (hd : 10*(r+s) ≤ dist (F.position q.x) (F.position z))
    (hs : 1 ≤ s*exp F.t) (hr : 0 < r) : Disjoint (F.region z s) q.guard := by
  refine Finset.disjoint_left.mpr fun w hw hw' => ?_
  have he := (F.moved_iff ..).mp hw
  have h₀ : dist (F.position w) (F.position z) ≤ 9*s := by
    apply le_of_mul_le_mul_right _ (exp_pos F.t)
    exact he.trans ((Nat.ceil_lt_add_one (by linarith only [hs] :
      0 ≤ 8*s*exp F.t)).le.trans (by linarith only [hs]))
  have h₁ := dist_triangle (F.position q.x) (F.position w) (F.position z)
  rw [dist_comm (F.position q.x) (F.position w)] at h₁
  have h₂ := pos_of_mul_pos_left (zero_lt_one.trans_le hs) (exp_pos F.t).le
  linarith only [hr,hρ,h₂,h₀,h₁,hd,h.close hw',exp_pos (-F.t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
