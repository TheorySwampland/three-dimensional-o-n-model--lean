module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Error

/-! Strictness persists on a patch of every returning small shell.
A common comparison constant controls the cost of both nonconcentric
pairs and the four-label estimate in the same displaced patch. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle reading)
open Cloud (Close)
open Collision.Gap (Setting)
open Pole (tip tip_ne_zero)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {α : ℝ}

theorem Control.contract (h : Control ν z Γ) (ha : 0 < α) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {r s : ℝ}, 0 < r → α*r ≤ s → Γ.rate s ≤ D * Γ.rate r := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/4 : ℝ) < 1)
  refine ⟨(16:ℝ)^n,one_le_pow₀ (by norm_num),?_⟩
  intro r s hr hs
  refine (h.anti (by positivity : 0 < (1/4:ℝ)^n * r)
    ((mul_le_mul_of_nonneg_right hn.le hr.le).trans hs)).trans ?_
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, show (1/4:ℝ) * ((1/4)^n * r) =
      (1/4)^n * r / 4 by ring]
    exact (h.quarter (by positivity)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

namespace Gap

open FirstZero.Orbit.Gap (tip_bounds patch_size_at restore_scale return_error)

variable {S : LatticeFamily} {μ : FieldLaw 2} {q : Cycle} {θ : Point 2} {ε : ℝ}

theorem anchor_at {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle} (h : SelectedAt ν S z μ Γ q) :
    ∃ (θ : Point 2) (b : ℝ), dist θ tip < 1/128 ∧ b < 2 ∧
      reading μ 2 0 θ = b * Γ.kernel 0 θ ^ 2 := by
  obtain ⟨x,y,hx,hy,hxy,hgap⟩ :=
    h.toSampleAt.near_gap h.strict tip_ne_zero.symm (by norm_num : (0:ℝ) < 1/256)
  have hp := sq_pos_of_pos (Ring.Control.kernel_pos Γ hxy)
  have hs : 0 - (y-x) = x-y := by abel
  have hn : 0 ≠ y-x := (sub_ne_zero.mpr hxy.symm).symm
  refine ⟨y-x, reading μ 2 x y / Γ.kernel x y ^ 2, ?_,
    (div_lt_iff₀ hp).mpr hgap, ?_⟩
  · have hd := dist_sub_sub_le y x tip 0
    rw [sub_zero] at hd
    linarith only [hx,hy,hd]
  · unfold Ring.Gauge.kernel at hp
    rw [h.toSnapshot.radial 2 hn, h.toSnapshot.radial 2 hxy, Ring.Gauge.kernel, Ring.Gauge.kernel,
      hs, div_mul_cancel₀ _ hp.ne']

theorem return_one_at (h : SelectedAt ν S z μ Γ q) (ht : 0 ≠ θ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v : Point 2,
      dist v (r • θ) < r*δ → |Γ.kernel 0 v / Γ.radial r - Γ.kernel 0 θ| < ε := by
  obtain ⟨η,hη,hr⟩ := h.inner 1 ht (half_pos hε)
  refine ⟨min η ‖θ‖, lt_min hη (norm_pos_iff.mpr ht.symm), ?_⟩
  filter_upwards [hr,q.radial_pos] with r hR hp v hv
  have hv₀ : 0 ≠ v := by
    rintro rfl
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hp.le] at hv
    exact hv.not_ge (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le)
  have hn : ([(0 : Point 2)] ++ [v]).Nodup := by simp [hv₀]
  have hd := hR (fun _ => 0) (fun _ => v)
    (by simpa only [List.ofFn_const,List.replicate_one] using hn)
    (fun _ => by simpa only [smul_zero,dist_self] using mul_pos hp hη)
    (fun _ => hv.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le))
  simp only [List.ofFn_const,List.replicate_one,pow_one,← joint_of_nodup_on h.toSnapshot hn,
    h.joint_pair hv₀,← h.pair ht] at hd
  have hg := Γ.positive hp
  rw [div_sub' hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg, mul_comm ε]
  exact hd.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hε) hg)

theorem return_two_at (h : SelectedAt ν S z μ Γ q) (ht : 0 ≠ θ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v w : Point 2,
      dist v (r • θ) < r*δ → dist w (r • θ) < r*δ →
      Estimate q.main ν z [0,0] [v,w] (Γ.radial r ^ 2 * reading μ 2 0 θ)
        (Γ.radial r ^ 2 * ε) := by
  obtain ⟨η,hη,hr⟩ := h.inner 2 ht hε
  refine ⟨η/2, half_pos hη, ?_⟩
  filter_upwards [hr,q.radial_pos] with r hR hp v w hv hw
  refine ⟨r*(η/2), mul_pos hp (half_pos hη), fun P N hi hP hN => ?_⟩
  have ha : Close (r*η) P (List.ofFn (fun _ : Fin 2 => r • (0 : Point 2))) := by
    rw [List.ofFn_const,smul_zero]
    exact hP.mono (mul_le_mul_of_nonneg_left (half_le_self hη.le) hp.le)
  have hb : Close (r*η) N (List.ofFn (fun _ : Fin 2 => r • θ)) := by
    have hh : Close (r*(η/2)) [v,w] [r • θ,r • θ] :=
      List.Forall₂.cons hv (List.Forall₂.cons hw List.Forall₂.nil)
    rw [List.ofFn_const]
    simpa only [← mul_add,add_halves] using! hN.trans hh
  obtain ⟨p,rfl,hp'⟩ := ha.tuple
  obtain ⟨n,rfl,hn⟩ := hb.tuple
  exact hR p n hi hp' hn

theorem nearby_return_at {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle} (h : SelectedAt ν S z μ Γ q) {θ : Point 2} {b ε : ℝ}
    (ht : 0 ≠ θ) (hθ : reading μ 2 0 θ = b * Γ.kernel 0 θ ^ 2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v w : Point 2,
      dist v (r • θ) < r*δ → dist w (r • θ) < r*δ →
      Estimate q.main ν z [0,0] [v,w] (b * Γ.kernel 0 v ^ 2) (ε * Γ.kernel 0 v ^ 2) ∧
      |Γ.kernel 0 w - Γ.kernel 0 v| ≤ ε * Γ.kernel 0 v ∧
      Γ.kernel 0 w ≤ 16 * Γ.kernel 0 v := by
  obtain ⟨η,hη,he⟩ := return_error (b := b) (Ring.Control.kernel_pos Γ ht) hε
  obtain ⟨ρ,hρ,h₁⟩ := return_one_at h ht hη
  obtain ⟨σ,hσ,h₂⟩ := return_two_at h ht hη
  refine ⟨min ρ σ,lt_min hρ hσ,?_⟩
  filter_upwards [q.radial_pos,h₁,h₂] with r hr ha hb v w hv hw
  have hρ' := mul_le_mul_of_nonneg_left (min_le_left ρ σ) hr.le
  have hσ' := mul_le_mul_of_nonneg_left (min_le_right ρ σ) hr.le
  obtain ⟨hd,hv',hw'⟩ := restore_scale (Γ.positive hr)
    (he (ha v (hv.trans_le hρ')) (ha w (hw.trans_le hρ')))
  have hr₂ := hb v w (hv.trans_le hσ') (hw.trans_le hσ')
  rw [hθ] at hr₂
  obtain ⟨κ,hκ,hest⟩ := hr₂
  refine ⟨⟨κ,hκ,fun P N hi hP hN => ?_⟩,hv',hw'⟩
  exact (abs_sub_le _ (Γ.radial r ^ 2 * (b * Γ.kernel 0 θ ^ 2)) _).trans
    ((add_le_add (hest P N hi hP hN) le_rfl).trans hd)

private theorem tip_near (h : SelectedAt ν S z μ Γ q) :
    ∀ᶠ w : Point 2 in 𝓝 0, 1/16 ≤ Γ.kernel w Pole.tip := by
  have hid : Tendsto id (𝓝 (0 : Point 2)) (𝓝 0) := tendsto_id
  have ht : Tendsto (fun w => Γ.kernel w Pole.tip) (𝓝 0) (𝓝 (Γ.kernel 0 Pole.tip)) :=
    (h.control.continuous (radius_pos (sub_ne_zero.mpr Pole.tip_ne_zero.symm))).tendsto.comp
      ((radius_continuous.tendsto _).comp (hid.sub_const Pole.tip))
  rw [h.tip] at ht
  exact ht.eventually_const_le (by norm_num)

theorem patch_control_at (h : SelectedAt ν S z μ Γ q) {θ : Point 2} {b : ℝ}
    (ht : dist θ Pole.tip < 1/128) (hb : b < 2)
    (hθ : reading μ 2 0 θ = b * Γ.kernel 0 θ ^ 2) :
    ∃ α δ : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ),
      ∀ v : Point 2, dist v (r • θ) < r*δ → ∀ w ∈ (Collision.Gap.patchAt Γ v ‖v‖ α).region,
        Estimate q.main ν z [0,0] [v,w] (b * Γ.kernel 0 v ^ 2)
          ((2-b)/96 * Γ.kernel 0 v ^ 2) ∧
        |Γ.kernel 0 w - Γ.kernel 0 v| ≤ (2-b)/96 * Γ.kernel 0 v ∧
        Γ.kernel 0 w ≤ 16 * Γ.kernel 0 v ∧ 1/16 ≤ Γ.kernel w Pole.tip := by
  have hne : 0 ≠ θ := (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans (tip_bounds ht).1)).symm
  have he : 0 < (2-b)/96 := by linarith only [hb]
  obtain ⟨η,hη,hret⟩ := nearby_return_at h hne hθ he
  obtain ⟨ρ,hρ,hnear⟩ := Metric.mem_nhds_iff.mp (tip_near h)
  let α := min (1/8) (η/16)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ η/16 := min_le_right ..
  refine ⟨α,min (1/8) (η/4),hα,min_le_left ..,by positivity,?_⟩
  filter_upwards [q.radial_pos,q.radial_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/32),
    q.radial_zero.eventually_lt_const (show 0 < ρ/4 by positivity),hret]
    with r hr hr' hs hR v hv w hw
  change r ≤ 1/32 at hr'
  change r < ρ/4 at hs
  have hsize := patch_size_at ht hr (min_le_left ..) hv
  have hset : Setting Pole.tip v ‖v‖ α :=
    ⟨Pole.tip_norm,rfl,(half_pos hr).trans_le hsize.1,
      by linarith only [hsize.2,hr'],hα,min_le_left ..⟩
  have hv' : dist v (r • θ) < r*η/4 := by
    rw [mul_div_assoc]
    exact hv.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) hr.le)
  have hw' : dist w (r • θ) < r*η := by
    have hd := (hset.dist_v_at hw).2
    rw [dist_comm] at hd
    linarith only [dist_triangle w v (r • θ),hv',hd,mul_pos hr hη,
      mul_le_mul_of_nonneg_left hsize.2 hα.le,mul_le_mul_of_nonneg_left hα' hr.le]
  obtain ⟨hest,hdiff,hmax⟩ := hR v w (by linarith only [hv',mul_pos hr hη]) hw'
  refine ⟨hest,hdiff,hmax,hnear (Metric.mem_ball.mpr ?_)⟩
  rw [dist_zero_right]
  linarith only [hs,hsize.2,(hset.norm_w_at hw).2]

theorem patch_scale_at (h : SelectedAt ν S z μ Γ q) (ha : 0 < α) (ha' : α ≤ 1/8) :
    ∃ C : ℝ, 256 ≤ C ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v : Point 2,
      r/2 ≤ ‖v‖ → ‖v‖ ≤ 2*r →
      Γ.Comparable (α*‖v‖) C ∧ Γ.rate (α*‖v‖) ≤ C * Γ.kernel 0 v := by
  obtain ⟨D,hD,hd⟩ := h.control.contract (half_pos ha)
  obtain ⟨K,hK,hk⟩ := h.inward 4 (by norm_num)
  have hK₀ : 0 ≤ K := by linarith only [hK]
  refine ⟨D*K,hK.trans (le_mul_of_one_le_left hK₀ hD),?_⟩
  filter_upwards [q.radial_pos,hk] with r hr hprice v hv hv'
  have hlo : α/2*r ≤ α*‖v‖ := by
    rw [show α/2*r = α*(r/2) by ring]
    exact mul_le_mul_of_nonneg_left hv ha.le
  have hhi : α*‖v‖ ≤ r :=
    (mul_le_mul_of_nonneg_right ha' (norm_nonneg v)).trans (by linarith only [hr,hv'])
  have bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 4*r) :
      Γ.rate (α*‖v‖) ≤ D*K * Γ.radial s := by
    rw [mul_assoc]
    exact (hd hr hlo).trans (mul_le_mul_of_nonneg_left
      (hprice.trans (mul_le_mul_of_nonneg_left (h.control.decrease hs hs') hK₀))
      (zero_le_one.trans hD))
  refine ⟨fun hs ht => bound hs (ht.trans (by linarith only [hhi])),?_⟩
  have hn : v ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le hv)
  refine bound (radius_pos (sub_ne_zero.mpr hn.symm)) ((Ring.radius_le_two_norm _).trans ?_)
  rw [zero_sub,norm_neg]
  linarith only [hv']

end Gap
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
