module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Stretch
import Mathlib.Tactic.Linarith

/-! Images of the lower and upper boxes under the flattening
reflection. Algebra inclusion only uses the interior of the image,
so the test may include points on the axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set Real Metric
open Corner (circle flip flip_eq Circles)
open Corner.Thin (strip strip_open strip_negative strip_positive fee)
open Biarc
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {A F Y : Set ℂ} {l w a d : ℝ} {z : ℂ}

local notation "𝓜" => planeNet G.net

theorem flatten_action (q : Circles G) (K : Kinematics G) (ha : |a| ≤ 11) :
    ∃ J : Conjugation H, J.act G.vacuum = G.vacuum ∧
      ∀ A : Set ℂ, IsOpen A → (∀ z ∈ A, ‖z‖ ≤ 1/100) →
        J.image (𝓜 A) = 𝓜 (flatten a '' A) := by
  by_cases h : a = 0
  · refine ⟨mirror G.base,modularConjugation_vacuum G.base.1 G.base.2,fun A ho _ => ?_⟩
    rw [Corner.Thin.reflected_window K ho]
    refine congrArg 𝓜 ?_
    ext z
    simp only [flatten,h,ite_true,mem_preimage,mem_image]
    constructor
    · exact fun hz => ⟨_,hz,starRingEnd_self_apply _⟩
    rintro ⟨u,hu,rfl⟩
    rwa [starRingEnd_self_apply]
  obtain ⟨m,hm⟩ := q (pole a) |2/a| (abs_pos.mpr (div_ne_zero two_ne_zero h))
  refine ⟨mirror m,modularConjugation_vacuum m.1 m.2,fun A ho hs => ?_⟩
  rw [show flatten a = circle (pole a) |2/a| from funext fun _ => ite_eq_right h]
  exact hm A ho (fun hz => pole_ne ha h (hs _ hz) rfl)

theorem half_axis (ha : ∀ z ∈ A, 0 ≤ z.im) (hz : z ∈ interior A) : 0 < z.im := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have he : z - (r/2) • Complex.I ∈ ball z r := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Complex.norm_I,mul_one,Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have h := ha _ (hb he)
  rw [Complex.sub_im,Complex.smul_im,smul_eq_mul,Complex.I_im,mul_one] at h
  linarith only [h,hr]

theorem in_strip (h : ∀ z ∈ A, |z.re| < w ∧ z.im ∈ Ico 0 d) :
    𝓜 A ≤ 𝓜 (strip w 0 d) := by
  have he : 𝓜 A = 𝓜 (interior A) := by simp only [planeNet,interior_interior]
  rw [he]
  refine UniqueCFT.Entropy.Pulse.planeNet_monotone _ fun z hz => ?_
  obtain ⟨hx,_,hy⟩ := h _ (interior_subset hz)
  exact ⟨hx,half_axis (fun _ hu => (h _ hu).2.1) hz,hy⟩

theorem near_chart (f : Frame) (hl : l ≤ 1/200) (hz : z ∈ (axial f).disk l) :
    ‖z‖ ≤ 1/100 := by
  have hu := axial_bound f (hl.trans (by norm_num)) hz
  linarith only [hu,hl]

theorem small_box (hl : l ∈ Ioc (0:ℝ) (1/200)) (ha : |a| ≤ 11)
    (hx : |z.re| < l/8) (hy : |z.im| < l/8) :
    ‖flatten a z‖ < l := by
  have hh : ‖z‖ < l/4 := by linarith only [Complex.norm_le_abs_re_add_abs_im z,hx,hy]
  have hs : ‖z‖ ≤ 1/100 := by linarith only [hh,hl.2]
  linarith only [flatten_norm ha hs,hh,hl.1]

theorem lower_box (f : Frame) (hl : l ∈ Ioc (0:ℝ) (1/200)) (ha : |a| ≤ 11) :
    strip (l/8) (-(l/8)) 0 ⊆ flatten a '' (arc (axial f) a ∩ (axial f).disk l) := by
  intro z hz
  have him := hz.2.2
  have hy : |z.im| < l/8 := abs_lt.mpr ⟨hz.2.1,him.trans (by linarith only [hl.1])⟩
  have he := axial_mem f (small_box hl ha hz.1 hy)
  refine ⟨flatten a z,⟨?_,he⟩,flatten_twice a z⟩
  rw [← flatten_below f ha (near_chart f hl.2 he),flatten_twice]
  exact him

theorem upper_box (f : Frame) (hl : l ∈ Ioc (0:ℝ) (1/200)) (ha : |a| ≤ 11) :
    strip (l/8) 0 (l/8) ⊆ flatten a '' (axial f).disk l := by
  intro z hz
  have hy : |z.im| < l/8 := (abs_of_pos hz.2.1).trans_lt hz.2.2
  exact ⟨_,axial_mem f (small_box hl ha hz.1 hy),flatten_twice a z⟩

theorem lower_disjoint (f : Frame) (hl : l ≤ 1/200) (ha : |a| ≤ 11) :
    Disjoint (flatten a '' (arc (axial f) a ∩ (axial f).disk l)) (strip w 0 d) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z,⟨hz,hu⟩,rfl⟩ he
  exact ((flatten_below f ha (near_chart f hl hu)).mpr hz).not_ge he.2.1.le

theorem test_box (f : Frame) (h : Display (axial f) a l w F Y)
    (hl : l ∈ Ioc (0:ℝ) (1/200)) (hw : 0 < w) (ha : |a| ≤ 11) :
    𝓜 (flatten a '' Y) ≤ 𝓜 (strip (l/100) 0 (4*w)) := by
  refine in_strip ?_
  rintro _ ⟨z,hz,rfl⟩
  have hi := h.localizes hz
  have hs := near_chart f (by linarith only [hl.2] : l/1000000 ≤ 1/200) hi
  refine ⟨?_,flatten_thin f ha hs hw (h.edge _ hz)⟩
  have ht := axial_bound f (by linarith only [hl.2] : l/1000000 ≤ 1) hi
  exact (Complex.abs_re_le_norm _).trans_lt (by linarith only [flatten_norm ha hs,ht,hl.1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
