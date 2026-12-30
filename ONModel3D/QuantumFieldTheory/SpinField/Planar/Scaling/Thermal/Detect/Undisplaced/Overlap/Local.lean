module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair moments of a Gaussian report in one block, for rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Overlap

open Scaling Scaling.Equator Scaling.Equator.Window
open Scaling.Equator.Window.Bridge Scaling.Equator.Window.Bridge.Overlap

section

variable {β : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites mem_observedSites)
open Window.Prediction (Profile)

variable {Λ S : Finset Site} {r s : ℕ} {x y c : Site} {C ν E : ℝ}
    {G : ℕ → ℝ} {I : Type} [Fintype I]

open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian.Bridge.Prediction (through_add_real misses through)
open MeasureTheory

variable {μ : ProbabilityMeasure (SpinConfiguration 2)}

private theorem density (hμ : Row β μ) {v : ℕ} {x : Site} (hv : 0 < v) (hx : (v:ℝ) ≤ ‖x‖) :
    NonGaussian.twoPoint μ x ≤ pointDecayConstant * NonGaussian.Threshold.boxDensity μ v := by
  obtain ⟨i,hi⟩ := Finite.exists_max fun i => (x i).natAbs
  have h : ‖x‖ ≤ ((x i).natAbs : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_
    rw [Int.norm_eq_abs,← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hi j
  have hv' : v ≤ (x i).natAbs := by exact_mod_cast hx.trans h
  refine (hμ.twoPoint_le_axial x i).trans ((hμ.axial_antitone hv').trans ((hμ.axial_upper hv).trans_eq ?_))
  rw [NonGaussian.Threshold.boxDensity,mul_div_assoc]

private theorem response_le (hμ : Row β μ) (hb : 0 ≤ β) (a b : ↥Λ) :
    response (freeGraph hb Λ) 1 a b ≤ twoPoint μ (b.val-a.val) := by
  have h := Length.Arrival.response_le hb le_rfl a b
  rwa [← hμ.state] at h

/-- The factor lost between the order sixteen and the second moment of the table. -/
def tax : ℝ := 1 + High.tariff 16

theorem one_le_tax : 1 ≤ tax := le_add_of_nonneg_right (High.tariff_nonneg 16)

private theorem at_precision {R : ℕ} {x : ↥Λ} (hb : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t ≤ R, Dose.arm β (box t) 0 ≤ G t) (A : Channel ↥Λ I) (D : Finset ↥Λ) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      E / (((R:ℝ)+1)^3 * G R^2)) (i : Fin 2) :
    Scaling.Equator.Window.Prediction.moment (hidden (freeGraph hb.1 Λ) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (LayerBridge.Capacity.splice D η ξ)) 16 ≤
        (4*C*C)^16 * (8*(1+((tax*E)*C^2 / Profile.tolerance C ν)^2))^4 * G R^16 := by
  refine (Infrared.Panel.White.Matched.at_precision (n := 16) (by decide) (by decide) hb h ha A D ξ
    hn hD hA hs i).trans_eq ?_
  have h₁ : High.shrink 16 C ν E ^ 4 = 8*(1+((tax*E)*C^2 / Profile.tolerance C ν)^2) := by
    unfold High.shrink tax
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  rw [mul_pow,mul_pow (4*C*C),show 16 = 4*4 by rfl,pow_mul (High.shrink _ _ _ _),h₁]

/-- The unpinned walk is charged at the smaller of the macroscopic
scale and the actual separation. No boundary loss enters this estimate. -/
theorem ordinary (hb : β ∈ Set.Icc 0 NonGaussian.betaChi) (hμ : Row β μ) (h : Prediction.Profile G C ν)
    (hg : ∀ t ≤ r, NonGaussian.boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2)
    (hr : 1 ≤ r) (A : Channel ↥Λ I) (D : Finset ↥Λ)
    (i j : Fin 2) (a b : ↥Λ) (hd : 2 ≤ Decay.Radial.rad (a.val-b.val)) :
    A.moment (NonGaussian.Bridge.freeGraph hb.1 Λ) D i j a b 1 ≤
      ordinaryCost C * G r^2 * proximity r a.val b.val ^ (2*ν) := by
  let g := NonGaussian.Bridge.freeGraph hb.1 Λ
  let s := min r (Decay.Radial.rad (a.val-b.val))
  have hs : 1 ≤ s := le_min hr (by omega)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hm := A.first g D i j a b
  have hu := (NonGaussian.Bridge.Prediction.through_add_real g D a b).trans_le
    (response_le hμ hb.1 a b)
  have hf : A.moment g D i j a b 1 ≤ NonGaussian.twoPoint μ (b.val-a.val) := by
    linarith only [hm,hu,show 0 ≤ (NonGaussian.Bridge.Prediction.misses g D a b).toReal from ENNReal.toReal_nonneg,
      show 0 ≤ (NonGaussian.Bridge.Prediction.through g D a b).toReal from ENNReal.toReal_nonneg]
  have hz : (s:ℝ) ≤ (↑(1:ℕ):ℝ) * ‖b.val - a.val‖ := by
    rw [Nat.cast_one,one_mul,← dist_eq_norm,dist_comm,← displacement]
    exact Nat.cast_le.mpr (min_le_right ..)
  have hi := density hμ (show 0 < s from hs) (by simpa only [Nat.cast_one,one_mul] using hz)
  have hv : NonGaussian.Threshold.boxDensity μ s ≤ 8 * (G s)^2 := by
    rw [NonGaussian.Threshold.boxDensity, div_le_iff₀ (by positivity)]
    refine (hg s (min_le_left ..)).trans ?_
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (s:ℝ)+1)
      (show (s:ℝ)+1 ≤ 2*s by linarith only [hs']) 3
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ (h.pos s).le (profile_far (x := a.val) (y := b.val) h hr) 2
  refine hf.trans (hi.trans ((mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left hsq (by norm_num))) Critical.pointDecayConstant_pos.le).trans_eq ?_))
  unfold ordinaryCost
  rw [mul_pow (8*C*G r),← Real.rpow_mul_natCast (proximity_pos ..).le]
  push_cast
  rw [mul_comm ν]
  ring

end

section

variable {β : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites mem_observedSites)
open Window.Prediction (Profile)

variable {Λ S : Finset Site} {r s : ℕ} {x y c : Site} {C ν E : ℝ}
    {G : ℕ → ℝ} {I : Type} [Fintype I]

/-- The additional pins may be anywhere in the complement of the
cut cube. The price applies to the full repeated-site table. -/
theorem estimate (hb : β ∈ Set.Icc 0 NonGaussian.betaChi) (h : Prediction.Profile G C ν) (ha : ∀ t ≤ r, Dose.arm β (box t) 0 ≤ G t)
    (A : Channel ↥Λ I) (D : Finset ↥Λ) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) {a : ↥Λ} (hx : a.val ∉ S) (hi : a.val ∈ move c (box (7*r)))
    (hv : move c (box (20*r)) ⊆ Λ)
    (hD : ∀ z ∈ D, z.val ∉ move a.val (box (Overlap.cut r S a.val y))) (i : Fin 2) :
    A.estimate (NonGaussian.Bridge.freeGraph hb.1 Λ) D (NonGaussian.Bridge.Prediction.coord i a) 16 ≤
      (singleCost C ν (tax*E) * G r^8 * edge r S a.val y ^ (8*ν))^2 := by
  refine A.estimate_bound _ _ (by decide : Even 16)
    (NonGaussian.Bridge.Prediction.coord_cont i a) (Channel.coord_bound i a) ?_
  intro ξ
  have hh := cut_le r S a.val y
  refine (at_precision hb h (fun t ht => ha t (ht.trans hh)) A D ξ
    (cut_support hr hi hv S y) hD hA (fun k => (he k).trans (precision_cut h hh hE)) i).trans ?_
  have hd := zero_lt_one.trans_le (edge_one r S a.val y)
  have hh' := profile_bound h hh hd (cut_ratio hr hx y)
  have hp := pow_le_pow_left₀ (h.pos _).le hh' 16
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  rw [mul_pow (8*C*G r),mul_pow (singleCost C ν (tax*E) * G r^8) (edge r S a.val y ^ (8*ν)),
    ← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le]
  unfold singleCost
  push_cast
  rw [show 8*ν*2 = ν*16 by ring]
  ring

theorem eighth (hb : β ∈ Set.Icc 0 NonGaussian.betaChi) (h : Prediction.Profile G C ν) (ha : ∀ t ≤ r, Dose.arm β (box t) 0 ≤ G t)
    (A : Channel ↥Λ I) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (i j : Fin 2) (a b : ↥Λ) (hi : a.val ∈ move c (box (7*r)))
    (hj : b.val ∈ move c (box (7*r))) (hd : 2 ≤ Decay.Radial.rad (a.val-b.val))
    (hx : a.val ∉ S) (hy : b.val ∉ S) :
    A.moment (NonGaussian.Bridge.freeGraph hb.1 Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) i j a b 8 ≤
      (256 * singleCost C ν (tax*E) ^ 2) * (G r^2)^8 * Overlap.product r S a.val b.val ^ (8*ν) := by
  let X := move a.val (box (Overlap.cut r S a.val b.val))
  let Y := move b.val (box (Overlap.cut r S b.val a.val))
  let D := Bridge.outside Λ X Y
  have hxy := cut_apart hd r S
  have ht : NonGaussian.Bridge.Prediction.observedSites Λ S ⊆ D :=
    outside_subset (cut_free hr hx _) (cut_free hr hy _)
  have hs : Split (NonGaussian.Bridge.freeGraph hb.1 Λ) D (NonGaussian.Bridge.Prediction.observedSites Λ X) :=
    split_cubes _ Λ (fun _ hu _ hv => apart hxy hu hv)
  have huh : a ∈ NonGaussian.Bridge.Prediction.observedSites Λ X := (NonGaussian.Bridge.Prediction.mem_observedSites ..).mpr (center_mem ..)
  have hw' : b ∉ NonGaussian.Bridge.Prediction.observedSites Λ X := fun h => by
    have hh' := apart hxy ((NonGaussian.Bridge.Prediction.mem_observedSites ..).mp h) (center_mem ..)
    exact hh'.not_ge (by rw [dist_self]; exact zero_le_one)
  have hl := estimate hb h ha A D hA hE he hr hx hi hv
    (y := b.val) (fun _ hz => (mem_filter.mp hz).2.1) i
  have hu := estimate hb h ha A D hA hE he hr hy hj hv
    (y := a.val) (fun _ hz => (mem_filter.mp hz).2.2) j
  have hc := singleCost_nonneg C ν (tax*E)
  have hk := zero_le_one.trans (edge_one r S a.val b.val)
  have hk' := zero_le_one.trans (edge_one r S b.val a.val)
  refine (A.two_roots _ _ ht hs huh hw' (by positivity) (by positivity) hl hu).trans_eq ?_
  rw [Overlap.product,Real.mul_rpow hk hk']
  ring

open MeasureTheory

theorem bounded (hb : β ∈ Set.Icc 0 NonGaussian.betaChi) (A : Channel ↥Λ I) (D : Finset ↥Λ) (i j : Fin 2) (a b : ↥Λ) :
    A.moment (NonGaussian.Bridge.freeGraph hb.1 Λ) D i j a b 2 ≤ 4 := by
  let g := NonGaussian.Bridge.freeGraph hb.1 Λ
  rw [A.moment_joint]
  have hz := norm_integral_le_of_norm_le_const (μ := (A.joint g D).toMeasure)
    (f := fun z => |A.cov g D z.1 z.2 i j a b|^2) (C := (2:ℝ)^2)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (A.cov_bound ..) 2)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at hz
  exact (le_abs_self _).trans (hz.trans_eq (by norm_num))

theorem pair {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (hb : β ∈ Set.Icc 0 NonGaussian.betaChi) (hμ : Row β μ) (h : Prediction.Profile G C ν)
    (ha : ∀ t ≤ r, Dose.arm β (box t) 0 ≤ G t)
    (hg : ∀ t ≤ r, NonGaussian.boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2)
    (A : Channel ↥Λ I) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (i j : Fin 2) (a b : ↥Λ) (hi : a.val ∈ move c (box (7*r)))
    (hj : b.val ∈ move c (box (7*r))) :
    A.moment (NonGaussian.Bridge.freeGraph hb.1 Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) i j a b 2 ≤
      pairCost C ν (tax*E) * (G r^2)^2 * Overlap.kernel ν r S a.val b.val := by
  have hK := kernel_nonneg ν r S a.val b.val
  have hp := pairCost_pos h.one ν (tax*E)
  by_cases hp' : a ∈ NonGaussian.Bridge.Prediction.observedSites Λ S ∨ b ∈ NonGaussian.Bridge.Prediction.observedSites Λ S
  · simp only [Channel.moment, A.cov_zero _ _ _ _ i j hp', abs_zero,
      zero_pow (by decide : 2 ≠ 0), integral_zero]
    positivity
  have hx : a.val ∉ S := fun h => hp' (.inl ((NonGaussian.Bridge.Prediction.mem_observedSites Λ S a).mpr h))
  have hy : b.val ∉ S := fun h => hp' (.inr ((NonGaussian.Bridge.Prediction.mem_observedSites Λ S b).mpr h))
  rw [pairCost,add_mul,add_mul]
  rcases lt_or_ge (Decay.Radial.rad (a.val-b.val)) 2 with hd|hd
  · have ho := ordinaryCost_nonneg C
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (bounded hb ..).trans ?_
    exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4)
      (close_kernel h hr hd S)).trans_eq (by ring)
  exact le_add_of_nonneg_of_le (by positivity)
    (second A _ _ i j a b (sq_pos_of_pos (h.pos r)) (ordinary hb hμ h hg hr A _ i j a b hd)
      (eighth hb h ha A hA hE he hr hv i j a b hi hj hd hx hy))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Overlap
end
