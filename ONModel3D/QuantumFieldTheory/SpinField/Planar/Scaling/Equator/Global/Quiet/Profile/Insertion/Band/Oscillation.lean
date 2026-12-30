module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Edge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the local oscillation of the field and the displacement
of the smooth cutoff separately. Only the oscillation on the ball
containing the actual band enters this bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set
open QFTInfra.Foundation (Point)

def Oscillation (F : Frame) (z : Site) (u : ℝ) (f : Point 2 → ℝ) (E : ℝ) : Prop :=
  ∀ x, dist x (F.position z) ≤ 34*u → |f x - f (F.position z)| ≤ E

def loss (F : Frame) (u B K E : ℝ) := E + B*(2*(K/u)*(F.ρ + exp (-F.t)))

def bandError (F : Frame) (u v : ℝ) (z : Site) (f : Point 2 → ℝ) : Site → ℝ :=
  F.bandWeight u v z f - f (F.position z) • (F.clip v - F.clip u)

variable {F : Frame} {u v B K E : ℝ} {z y : Site} {x : Point 2} {f : Point 2 → ℝ}

theorem Oscillation.nonneg (he : F.Oscillation z u f E) (hu : 0 < u) : 0 ≤ E :=
  (abs_nonneg _).trans (he (F.position z) (by rw [dist_self]; positivity))

theorem loss_nonneg (hρ : 0 < F.ρ) (hu : 0 < u) (hb : 0 ≤ B) (hk : 0 < K) (he : 0 ≤ E) :
    0 ≤ F.loss u B K E := by unfold loss; positivity

private theorem edge_shift (h : Edge K) (hK : 0 < K) (hu : 0 < u) (hv : u ≤ v)
    (hx : dist (F.position (z-y)) x ≤ F.ρ + exp (-F.t)) :
    |cut v (x-F.position z) - cut v (F.position y)| ≤ K/u*(F.ρ + exp (-F.t)) := by
  have he := h v (hu.trans_le hv) (x-F.position z) (-F.position y)
  have hl : x-F.position z - -F.position y = x-F.position (z-y) := by
    rw [position_sub]
    abel
  rw [cut_neg,hl,← dist_eq_norm,dist_comm] at he
  exact he.trans (mul_le_mul (div_le_div_of_nonneg_left hK.le hu hv) hx
    dist_nonneg (div_pos hK hu).le)

private theorem band_near (h : Edge K) (hK : 0 < K) (hu : 0 < u) (hv : u ≤ v)
    (ht : 128 ≤ u*exp F.t) (hm : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (he : F.Oscillation z u f E)
    (hy : y ∈ Count.annulus (Count.inner (exp F.t) u))
    (hx : dist (F.position (z-y)) x ≤ F.ρ + exp (-F.t)) :
    |F.band u v z f x - f (F.position z) * (cut v (F.position y) - cut u (F.position y))| ≤
      F.loss u B K E := by
  have hr : dist x (F.position z) ≤ 34*u := by
    have h₀ : ‖F.position y‖ ≤ 32*u := by
      rw [position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
      exact Count.inner_outer ht hy
    have hh := dist_triangle (F.position z) (F.position (z-y)) x
    rw [dist_comm (F.position z) x,dist_eq_norm (F.position z),position_sub,sub_sub_cancel] at hh
    rw [position_sub] at hx
    linarith only [hh,hx,h₀,hm,hu]
  let b := cut v (x-F.position z) - cut u (x-F.position z)
  let a := cut v (F.position y) - cut u (F.position y)
  have hb : |b| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ b from sub_nonneg.mpr (cut_mono hu hv _))]
    exact (sub_le_self _ (cut_mem _ _).1).trans (cut_mem _ _).2
  have hba : |b-a| ≤ 2*(K/u)*(F.ρ + exp (-F.t)) := by
    unfold a b
    rw [sub_sub_sub_comm,two_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add (edge_shift h hK hu hv hx)
      (edge_shift h hK hu le_rfl hx))
  have hh : F.band u v z f x - f (F.position z) * a =
      (f x - f (F.position z))*b + f (F.position z)*(b-a) := by
    simp only [band,blank,removed,Pi.sub_apply,b]
    ring
  change |F.band u v z f x - f (F.position z) * a| ≤ _
  rw [hh,loss]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans (he x hr)
  rw [abs_mul,abs_of_nonneg (hf.range _).1]
  exact mul_le_mul (hf.range _).2 hba (abs_nonneg _)
    ((hf.range 0).1.trans (hf.range 0).2)

theorem bandError_le (hρ : 0 < F.ρ) (h : Edge K) (hK : 0 < K)
    (hu : 0 < u) (hv : u ≤ v) (ht : 128 ≤ u*exp F.t) (hm : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (he : F.Oscillation z u f E)
    (hy : y ∈ Count.annulus (Count.inner (exp F.t) u)) :
    |F.bandError u v z f y| ≤ F.loss u B K E * ((exp F.t)^3)⁻¹ := by
  have ha := amp_pos F.ν F.t
  have hs := site_error hρ (hf.band F z hu hv).integrable
    (fun _ hx => band_near h hK hu hv ht hm hf he hy hx)
  have hc : F.cellUnit * amp F.ν F.t = ((exp F.t)^3)⁻¹ := div_mul_cancel₀ _ ha.ne'
  have hh : F.bandError u v z f y = (F.site (F.band u v z f) (z-y) -
      f (F.position z) * (cut v (F.position y) - cut u (F.position y)) * F.cellUnit) *
      amp F.ν F.t := by
    rw [sub_mul,mul_assoc _ F.cellUnit,hc]
    simp only [bandError,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bandWeight,clip]
    ring
  rw [hh,abs_mul,abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_right hs ha.le).trans_eq (by rw [mul_assoc,hc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
