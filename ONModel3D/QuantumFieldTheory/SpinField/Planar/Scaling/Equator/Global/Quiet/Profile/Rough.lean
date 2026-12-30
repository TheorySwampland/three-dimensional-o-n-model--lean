module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The shells attenuate the correlation between a sensor of unit mass
near the origin and any reading beyond the last shell. The sensor enters
through its mass and the aligned magnetization of the central box only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Scaling.Thermal.Dose (arm)
open Sphere
open Sphere.Barrier (Spin.probe Spin.continuous_probe Spin.pair)
open Sphere.Barrier.Shell (inside loss loss_nonneg Stock)
open Critical.Cut (box_subset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Ω : Finset Site}
    {R s n : ℕ} {K k δ c : ℝ} {W : Reading ↥Ω}

/-- The sensor after each of its spins is predicted from its own wall. -/
def blur (s : ℕ) (f : ↥Ω → ℝ) : Reading ↥Ω :=
  fun z => ∑ j, f j * sample Ω (wall s j.val) z

theorem continuous_blur (s : ℕ) (f : ↥Ω → ℝ) : Continuous (blur s f) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_sample (wall s j.val).continuous)

theorem blur_le (s : ℕ) {f : ↥Ω → ℝ} (hf : 0 ≤ f) (z : ↥Ω → Circle) :
    |blur s f z| ≤ arm betaChi (box s) 0 * ∑ j, f j := by
  rw [mul_comm,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (hf j)]
  exact mul_le_mul_of_nonneg_left (wall_le s j.val _) (hf j)

theorem blur_supported {f : ↥Ω → ℝ} (hf : ∀ j : ↥Ω, j.val ∉ box s → f j = 0)
    (hR : 2*s+1 ≤ R) : Supported (inside Ω R) (blur s f) := by
  intro z w h
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val ∈ box s
  · rw [wall_supported hj hR z w h]
  · rw [hf j hj,zero_mul,zero_mul]

private theorem average_sum (hW : Continuous W) (f : ↥Ω → ℝ) (F : ↥Ω → Reading ↥Ω)
    (hF : ∀ j, Continuous (F j)) (G : Reading ↥Ω) (hG : Continuous G) :
    Twist.average W ((fun z => ∑ j, f j * F j z) * G) = ∑ j, f j * Twist.average W (F j * G) := by
  unfold Twist.average
  simp_rw [← mul_div_assoc,← integral_const_mul]
  rw [← Finset.sum_div,← integral_finsetSum]
  · congr 1
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Pi.mul_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro j _
    exact (continuous_const.mul (((hF j).mul hG).mul hW)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem blur_average (o : ↥Ω) {a : Site → ℝ} (ha : 0 ≤ a) (hz : ∀ y ∈ box R, a y = 0)
    (hΩ : box R ⊆ Ω) (hR : 2*s+1 ≤ R) {f g : ↥Ω → ℝ}
    (hf : ∀ j : ↥Ω, j.val ∉ box s → f j = 0) (hg : ∀ j : ↥Ω, j.val ∈ box R → g j = 0) :
    Twist.average (Barrier.Shell.weight o Ω a) (blur s f * Spin.probe g) =
      Twist.average (Barrier.Shell.weight o Ω a) (Spin.probe f * Spin.probe g) := by
  have hW := (Barrier.Shell.ferro o Ω ha).continuous
  have h₁ := average_sum hW f (fun j => sample Ω (wall s j.val))
    (fun j => continuous_sample (wall s j.val).continuous) _ (Spin.continuous_probe g)
  have h₂ := average_sum hW f (fun j z => XY.im (z j))
    (fun j => XY.continuous_im.comp (continuous_apply j)) _ (Spin.continuous_probe g)
  refine h₁.trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h₂.symm)
  by_cases hj : j.val ∈ box s
  · have hd : move j.val (box s) ⊆ box R := Shell.Arm.move_subset hj (by omega)
    rw [wall_average o j ((neighborhood_wall hj hR).trans hΩ) (fun y hy => hz y (hd hy))
      (fun i hi => hg i (hd hi))]
  · rw [hf j hj,zero_mul,zero_mul]

private theorem average_square (hW : Ferro W) {F : Reading ↥Ω} (hF : Continuous F)
    (h : ∀ z, |F z| ≤ c) : Twist.average W (F*F) ≤ c^2 := by
  have hm := Twist.total_pos hW.continuous hW.pos
  rw [Twist.average,div_le_iff₀ hm,← integral_const_mul]
  refine integral_mono
    (((hF.mul hF).mul hW.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_const.mul hW.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun z => mul_le_mul_of_nonneg_right ?_ (hW.pos z).le
  change F z * F z ≤ c^2
  rw [← sq]
  exact sq_le_sq' (abs_le.mp (h z)).1 (abs_le.mp (h z)).2

/-- The field may be arbitrary near the origin and beyond the shells. -/
theorem attenuate (o : ↥Ω) (hR : 8 ≤ R) (hs : 2*s+1 ≤ R) (hΩ : box R ⊆ Ω)
    (hk : 1 < k) (hδ : 0 ≤ δ) (h : Stock ν K k δ Ω R n) {p f g : ↥Ω → ℝ}
    (hp : 0 ≤ p) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hi : ∀ i : ↥Ω, i.val ∉ box s → f i = 0)
    (hb : ∀ i : ↥Ω, i.val ∈ box (1024^n*R) → δ ≤ p i)
    (ho : ∀ i : ↥Ω, i.val ∈ box (1024^n*R) → g i = 0) :
    Probe.Box.pair p f g ^ 2 ≤
      loss k ^ n * (arm betaChi (box s) 0 * ∑ j, f j)^2 * Probe.Box.pair 0 g g := by
  obtain ⟨t,H,b,_,ht,_,_,hb₀,_,_,_,_,he⟩ := Barrier.Shell.iterate o hR hk hδ h
    (Finset.Subset.refl _) Finset.sdiff_subset (a := 0) le_rfl (fun _ _ => rfl) hg ho
  have hl : (fun i : ↥Ω => t i.val) ≤ p := by
    intro i
    by_cases hi : i.val ∈ box (1024^n*R)
    · exact (ht.2.1 _).trans (hb i hi)
    · simp only [ht.2.2.2 _ hi]
      exact hp i
  have hx : 0 ≤ Probe.Box.pair p f g := by
    rw [Probe.Box.pair_eq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hf i) (hg j)) (Current.Twist.transverse_nonneg _ _ _)
  refine (pow_le_pow_left₀ hx (Probe.Box.pair_anti (fun i => ht.1 i.val) hl hf hg) 2).trans ?_
  specialize he _ (continuous_blur s f) (blur_supported hi hs)
  rw [zero_add,zero_add] at he
  have hg' (i : ↥Ω) (hm : i.val ∈ box R) : g i = 0 :=
    ho i (box_subset (Nat.le_mul_of_pos_left _ (by positivity)) hm)
  have hr := blur_average o ht.1 ht.2.2.1 hΩ hs hi hg'
  rw [show Probe.Box.pair (fun i : ↥Ω => t i.val) f g = _ from Spin.pair o t f g,
    show Twist.average (induced betaChi o Ω * Pressure.field t) (Spin.probe f * Spin.probe g) = _
      from hr.symm]
  refine he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (loss_nonneg hk) n)) (Barrier.Shell.zero_nonneg o g))
  exact average_square (Barrier.Shell.ferro o H hb₀) (continuous_blur s f) (blur_le s hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
