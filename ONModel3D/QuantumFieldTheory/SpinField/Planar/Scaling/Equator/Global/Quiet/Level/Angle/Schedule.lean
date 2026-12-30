module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Cross

/-! Products of averaged marks in which every factor has its own cutoff. They
have the Wightman inner products, so one averaged mark applied to the limit
of a word converges to the longer word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Critical.Vacuum (moment pairing reverseAdjoint)
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Transfer (letter_total)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

section Dense

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F]

/-- Weak convergence against a total family and convergence of the norm
give strong convergence. -/
theorem strong_of_total {ι : Type*} {v : ι → E} (hv : UniqueCFT.GNS.Spectrum.Wick.Total v)
    (I : E →ₗᵢ[ℂ] F) {q : ℕ → F} {x : E}
    (hw : ∀ i, Tendsto (fun n => ⟪I (v i),q n⟫_ℂ) atTop (𝓝 ⟪v i,x⟫_ℂ))
    (hq : Tendsto (fun n => ‖q n‖) atTop (𝓝 ‖x‖)) : Tendsto q atTop (𝓝 (I x)) := by
  obtain ⟨R,hR⟩ := hq.bddAbove_range
  have hb (n : ℕ) : ‖q n‖ ≤ R := hR ⟨n,rfl⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hb 0)
  have hall (y : E) : Tendsto (fun n => ⟪I y,q n⟫_ℂ) atTop (𝓝 ⟪y,x⟫_ℂ) := by
    refine hv.induction (P := fun y => Tendsto (fun n => ⟪I y,q n⟫_ℂ) atTop (𝓝 ⟪y,x⟫_ℂ)) ?_ hw
      (by simp) (fun a b ha hb => by simpa only [map_add,inner_add_left] using ha.add hb)
      (fun c a ha => by simpa only [map_smul,inner_smul_left] using ha.const_mul _) y
    refine isClosed_of_closure_subset fun y hy => Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hd : 0 < ε / (3*(R+‖x‖+1)) := by positivity
    obtain ⟨w,hw',hyw⟩ := Metric.mem_closure_iff.mp hy _ hd
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hw' (ε/3) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have h₁ : ‖⟪I (y-w),q n⟫_ℂ‖ ≤ ε/3 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [I.norm_map,← dist_eq_norm]
      calc
        _ ≤ ε / (3*(R+‖x‖+1)) * (R+‖x‖+1) :=
          mul_le_mul hyw.le ((hb n).trans (by linarith only [norm_nonneg x])) (norm_nonneg _) hd.le
        _ = _ := by field_simp
    have h₂ : ‖⟪y-w,x⟫_ℂ‖ < ε/3 := by
      refine (norm_inner_le_norm _ _).trans_lt ?_
      rw [← dist_eq_norm]
      calc
        _ ≤ ε / (3*(R+‖x‖+1)) * ‖x‖ := mul_le_mul_of_nonneg_right hyw.le (norm_nonneg _)
        _ < ε / (3*(R+‖x‖+1)) * (R+‖x‖+1) := mul_lt_mul_of_pos_left (by linarith only [hR0]) hd
        _ = _ := by field_simp
    have h₃ := hN n hn
    rw [dist_eq_norm] at h₃ ⊢
    have hs : ⟪I y,q n⟫_ℂ - ⟪y,x⟫_ℂ = ⟪I (y-w),q n⟫_ℂ + (⟪I w,q n⟫_ℂ - ⟪w,x⟫_ℂ) - ⟪y-w,x⟫_ℂ := by
      rw [map_sub,inner_sub_left,inner_sub_left]
      ring
    rw [hs]
    calc
      _ ≤ ‖⟪I (y-w),q n⟫_ℂ + (⟪I w,q n⟫_ℂ - ⟪w,x⟫_ℂ)‖ + ‖⟪y-w,x⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ (‖⟪I (y-w),q n⟫_ℂ‖ + ‖⟪I w,q n⟫_ℂ - ⟪w,x⟫_ℂ‖) + ‖⟪y-w,x⟫_ℂ‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ < ε := by linarith only [h₁,h₂,h₃]
  have hs : Tendsto (fun n => ‖q n - I x‖^2) atTop (𝓝 0) := by
    have h := ((hq.pow 2).sub ((Complex.continuous_re.tendsto _).comp (hall x) |>.const_mul 2)).add
      (tendsto_const_nhds (x := ‖x‖^2))
    have hz : ‖x‖^2 - 2 * (⟪x,x⟫_ℂ).re + ‖x‖^2 = 0 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) x
      change (⟪x,x⟫_ℂ).re = _ at this
      rw [this]
      ring
    change Tendsto _ _ (𝓝 (‖x‖^2 - 2 * (⟪x,x⟫_ℂ).re + ‖x‖^2)) at h
    rw [hz] at h
    refine h.congr fun n => ?_
    have := norm_sub_sq (𝕜 := ℂ) (q n) (I x)
    rw [this,I.norm_map]
    have hc : RCLike.re ⟪q n,I x⟫_ℂ = (⟪I x,q n⟫_ℂ).re := by
      rw [← inner_conj_symm]
      exact Complex.conj_re _
    rw [hc]
    rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := hs.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using this

end Dense

section Schedule

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))

/-- Averaged marks with separate cutoffs. -/
def schedule (n : ℕ) (w : List (Mark hm × (ℕ → ℕ))) : space Q →L[ℂ] space Q :=
  (w.map fun b => b.1.pulse H (level_pos (b.2 n))).prod

theorem schedule_append (n : ℕ) (u v : List (Mark hm × (ℕ → ℕ))) :
    schedule H n (u ++ v) = schedule H n u * schedule H n v := by
  rw [schedule,List.map_append,List.prod_append]
  rfl

theorem schedule_star (n : ℕ) (w : List (Mark hm × (ℕ → ℕ))) :
    star (schedule H n w) = schedule H n w.reverse := by
  induction w with
  | nil => exact ContinuousLinearMap.adjoint_one
  | cons b w ih =>
    have he : star (schedule H n (b :: w)) =
        star (schedule H n w) * star (b.1.pulse H (level_pos (b.2 n))) :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [he,(b.1.pulse_self H _).star_eq,ih,List.reverse_cons,schedule_append]
    rfl

theorem schedule_same (n : ℕ) (g : ℕ → ℕ) (w : List (Mark hm)) :
    schedule H n (w.map fun b => (b,g)) = product H (g n) w := by
  rw [schedule,product,List.map_map]
  rfl

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
