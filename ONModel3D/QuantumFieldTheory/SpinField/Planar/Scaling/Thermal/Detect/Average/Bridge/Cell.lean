module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Prediction.Lattice

/-! Comparison for the two actual side bands of a finite free graph, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge

section

variable {β : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset

open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites)
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Thermal.Dose (arm)
open Window.Prediction (Profile)
variable {Λ S J : Finset Site} {c x : Site} {C ν E : ℝ} {G : ℕ → ℝ}
    {r m : ℕ} {K : Type} [Fintype K]
open NonGaussian.Bridge.Prediction (mem_observedSites)
open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian (boxSum twoPoint)


theorem separated_response {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : Row β μ) (h : Prediction.Profile G C ν)
    (hr : 1 ≤ r) (hg : NonGaussian.boxSum μ r ≤ ((r:ℝ)+1)^3 * G r^2)
    (hm : 2 ≤ m) (hc : Critical.pointDecayConstant ≤ m) (z : Site)
    (hz : (r:ℝ) ≤ m * ‖z‖) :
    NonGaussian.twoPoint μ z ≤ 256 * expense C m ^ 2 * (G r)^2 := by
  have hi := hμ.twoPoint_le_density (show 0 < r from hr)
    (show 0 < m by omega) hz
  have ht : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hv : NonGaussian.Threshold.boxDensity μ r ≤ 8 * (G r)^2 := by
    rw [NonGaussian.Threshold.boxDensity,div_le_iff₀ (by positivity)]
    refine hg.trans ?_
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)+1)
      (show (r:ℝ)+1 ≤ 2*r by linarith only [ht]) 3
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  have hu : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have he : (m:ℝ)^6 ≤ expense C m := by
    have hp : 1 ≤ 4*C*C := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h.one) h.one
    exact (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ m) (show (m:ℝ) ≤ 2*m by linarith) 6).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp))
  have hb : Critical.pointDecayConstant * (m:ℝ)^3 ≤ expense C m ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg _) 3)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hu (show 3+1 ≤ 6 by decide)).trans
      (he.trans (le_self_pow₀ (expense_one h.one hm) (by decide)))
  refine hi.trans ?_
  have hp := Critical.pointDecayConstant_pos
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hb,sq_nonneg (expense C m)]) (sq_nonneg _)

variable [Coupling β] in
theorem lattice_second {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : Row β μ) (h : Prediction.Profile G C ν)
    (ha : ∀ t : ℕ, Dose.arm β (box t) 0 ≤ G t)
    (g : Ramp.Gap c r J) {N H : ℝ} (hN : 1 ≤ N)
    (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r) (hm : 16*N ≤ m) (hc : Critical.pointDecayConstant ≤ m)
    (hg : NonGaussian.boxSum μ r ≤ ((r:ℝ)+1)^3 * G r^2)
    (hv : move c (box (4*r)) ⊆ Λ)
    (A : Channel ↥Λ K) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hs : 2 * E * C^2 ≤ Window.Prediction.Profile.tolerance C ν * m)
    (hh : 1 ≤ H) (a b : ↥Λ) (hx : a.val ∈ g.left.band) (hy : b.val ∈ g.right.band)
    (i j : Fin 2) :
    A.moment (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) i j a b 2 ≤
      (256 * expense C m ^ 2) * (G r ^ 2)^2 * (H^25 * Channel.fraction
        (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) a b (NonGaussian.twoPoint μ (b.val-a.val)) +
        2 * (root r S a.val * root r S b.val)^13 / H) := by
  have hr' : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith only [hN,hr])
  have hm' : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith only [hN,hm])
  have hX := root_one hr' S a.val
  have hY := root_one hr' S b.val
  have hR := hμ.response_le_twoPoint le_rfl a b
  by_cases hs' : a ∈ NonGaussian.Bridge.Prediction.observedSites Λ S ∨ b ∈ NonGaussian.Bridge.Prediction.observedSites Λ S
  · have hz := (Channel.fraction_bounds _ (NonGaussian.Bridge.Prediction.observedSites Λ S) a b hR).1
    simp only [Channel.moment, A.cov_zero _ _ _ _ i j hs', abs_zero, zero_pow (by decide : 2 ≠ 0),
      MeasureTheory.integral_zero]
    positivity
  have hax : a.val ∉ S := fun he => hs' (.inl ((NonGaussian.Bridge.Prediction.mem_observedSites Λ S a).mpr he))
  have hby : b.val ∉ S := fun he => hs' (.inr ((NonGaussian.Bridge.Prediction.mem_observedSites Λ S b).mpr he))
  let X := move a.val (box (room r m S a.val))
  let Y := move b.val (box (room r m S b.val))
  let D := Bridge.outside Λ X Y
  have hxy := room_separation g S hN hr hm hw hx hy
  have ht : NonGaussian.Bridge.Prediction.observedSites Λ S ⊆ D :=
    outside_subset (room_free hr' hm' hax) (room_free hr' hm' hby)
  have hd : Split (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) D (NonGaussian.Bridge.Prediction.observedSites Λ X) :=
    split_cubes _ Λ (fun _ hu _ hv => apart hxy hu hv)
  have huh : a ∈ NonGaussian.Bridge.Prediction.observedSites Λ X := (NonGaussian.Bridge.Prediction.mem_observedSites ..).mpr (center_mem ..)
  have hw' : b ∉ NonGaussian.Bridge.Prediction.observedSites Λ X := fun h => by
    have hh' := apart hxy ((NonGaussian.Bridge.Prediction.mem_observedSites ..).mp h) (center_mem ..)
    exact hh'.not_ge (by rw [dist_self]; exact zero_le_one)
  have hz : (r:ℝ) ≤ m * ‖b.val - a.val‖ := by
    have hm' : 2*N ≤ m := by linarith only [hm,hN]
    rw [← dist_eq_norm,dist_comm]
    exact ((div_le_iff₀' (by positivity : 0 < 2*N)).mp (wings g hN hw hx hy)).trans
      (mul_le_mul_of_nonneg_right hm' dist_nonneg)
  have hb : β ∈ Set.Icc 0 NonGaussian.betaChi := ⟨(coupling_pos β).le,coupling_le β⟩
  refine A.observed_bound _ _ ht hd huh hw' (sq_pos_of_pos (h.pos r))
    (expense_one h.one hm') hX hY hh hR (separated_response hμ h hr' hg hm' hc _ hz) ?_ ?_
  · exact room_estimate hb h ha A D hA hE he hr' hm' hs hax
      (band_cover g.left hx) hv (fun _ hz => (mem_filter.mp hz).2.1) i
  exact room_estimate hb h ha A D hA hE he hr' hm' hs hby
    (band_cover g.right hy) hv (fun _ hz => (mem_filter.mp hz).2.2) j

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.High

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.High

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (boxSum)

open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)

variable (β) in
variable [Coupling β] in
def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℝ) (p : ℕ) (K : ℝ) : Prop :=
  ∀ {Λ : Finset Site} {I : Type} [Fintype I] {R : ℕ}
    (A : Channel ↥Λ I) (D : Finset ↥Λ) (ξ : Pattern 2 Λ) {x : ↥Λ},
      (R:ℝ) * Thermal.m β ≤ 1 → move x.val (box (R+1)) ⊆ Λ →
      (∀ y ∈ D, y.val ∉ move x.val (box R)) →
      (∀ k, 0 ≤ A.amp k) →
      (∀ z, A.price z ≤ 4*M / NonGaussian.boxSum ν R) →
      ∀ i : Fin 2, Window.Prediction.moment (hidden (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) D ξ).toMeasure
        (A.input D ξ) (fun η => NonGaussian.Bridge.Prediction.coord i x (splice D η ξ)) (2*p) ≤
        K * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)^p

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.High
end
