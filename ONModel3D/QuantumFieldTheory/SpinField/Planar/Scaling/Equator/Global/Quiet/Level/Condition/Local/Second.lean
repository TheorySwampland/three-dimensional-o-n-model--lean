module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Box
import Mathlib.Tactic.Linarith

/-! The second moment of the posterior covariance of two distant spins in
a positive field. It combines the walks that miss the pinned spins and
the common spin with the local moments in two small cubes. Only the
field near the two sites has to be weak. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Thermal.Dose (arm)
open Equator.Window.Prediction (Profile Profile.tolerance)
open Equator.Window.Bridge

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {Λ S : Finset Site} {C ν m E H p : ℝ}
    {G : ℕ → ℝ} {r n : ℕ} {ι : Type} [Fintype ι]

theorem ghost_estimate (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t ≤ r, arm betaChi (box t) 0 + m/2 * boxSum μ t ≤ G t)
    (o : ↥Λ) {f : ↥Λ → ℝ} (hf : 0 ≤ f) (A : Channel ↥Λ ι) {D : Finset ↥Λ} (ho : o ∈ D)
    (hA : ∀ k, 0 ≤ A.amp k) (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hn : 2 ≤ n) (hs : 2 * E * C^2 ≤ Profile.tolerance C ν * n)
    {a : ↥Λ} (hx : a.val ∉ S) (hv : move a.val (box (r+1)) ⊆ Λ)
    (hm : ∀ z : ↥Λ, z.val ∈ move a.val (box r) → f z ≤ m)
    (hD : ∀ y ∈ D, y.val ∉ move a.val (box (room r n S a.val))) (i : Fin 2) :
    A.estimate (ghost betaChi_pos.le o hf) D (coord i a) 16 ≤
      expense C n ^ 2 * (G r ^ 2)^8 * root r S a.val ^ 168 := by
  refine le_trans ?_ (cost_scale h hr hn hx)
  refine A.estimate_bound _ _ (by decide : Even 16)
    (coord_cont i a) (Channel.coord_bound i a) ?_
  intro ξ
  have hl := room_le r n S a.val
  rcases (Nat.eq_zero_or_pos (room r n S a.val)) with ht|ht
  · have hd := continuous_splice D
    have hF : Equator.Window.Prediction.Test (fun η => coord i a
        (StatisticalMechanics.LayerBridge.Capacity.splice D η ξ)) 1 :=
      ⟨((coord_cont i a).comp (hd.comp (continuous_id.prodMk continuous_const))).measurable,
        fun _ => Channel.coord_bound ..⟩
    rw [ht]
    refine (hF.moment_le _ (A.input_cont D ξ).measurable 16).trans ?_
    exact pow_le_pow_left₀ zero_le_one
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by norm_num) h.one) h.initial) 16
  have hsub {s t : ℕ} (hst : s ≤ t) : move a.val (box s) ⊆ move a.val (box t) := fun z hz =>
    in_cube.mpr ((in_cube.mp hz).trans (Nat.cast_le.mpr hst))
  exact field_single hμ h (fun t ht' => ha t (ht'.trans hl)) o hf A ho ξ
    ((hsub (Nat.succ_le_succ hl)).trans hv) hD (fun z hz => hm z (hsub hl hz)) hA
    (fun z => (he z).trans (precision_room h hn ht hE hs)) i

private theorem ghost_split (o : ↥Λ) {f : ↥Λ → ℝ} (hf : 0 ≤ f) {X Y : Finset Site}
    (h : ∀ u ∈ X, ∀ v ∈ Y, 1 < dist u v) (ho : o ∈ outside Λ X Y) :
    Split (ghost betaChi_pos.le o hf) (outside Λ X Y) (observedSites Λ X) := by
  intro e
  cases e with
  | inl e => exact split_cubes betaChi_pos.le Λ h e
  | inr i =>
    right
    change (i ∈ outside Λ X Y ∨ i ∈ observedSites Λ X) ∧ (o ∈ outside Λ X Y ∨ o ∈ observedSites Λ X) ∨
      (i ∈ outside Λ X Y ∨ i ∉ observedSites Λ X) ∧ (o ∈ outside Λ X Y ∨ o ∉ observedSites Λ X)
    by_cases hi : i ∈ observedSites Λ X
    · exact .inl ⟨.inr hi,.inl ho⟩
    · exact .inr ⟨.inr hi,.inl ho⟩

/-- The number p measures the mass of the walks that miss all pins. -/
theorem ghost_second (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t ≤ r, arm betaChi (box t) 0 + m/2 * boxSum μ t ≤ G t)
    (o : ↥Λ) {f : ↥Λ → ℝ} (hf : 0 ≤ f) (hS : o.val ∈ S)
    (A : Channel ↥Λ ι) (hA : ∀ k, 0 ≤ A.amp k) (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hn : 2 ≤ n) (hs : 2 * E * C^2 ≤ Profile.tolerance C ν * n)
    (hh : 1 ≤ H) (hp : 0 ≤ p) (hp' : p ≤ 1) (a b : ↥Λ)
    (hv : move a.val (box (r+1)) ⊆ Λ) (hv' : move b.val (box (r+1)) ⊆ Λ)
    (hm : ∀ z : ↥Λ, z.val ∈ move a.val (box r) → f z ≤ m)
    (hm' : ∀ z : ↥Λ, z.val ∈ move b.val (box r) → f z ≤ m)
    (hab : 2*(r:ℝ) + 1 < dist a.val b.val)
    (hq : (misses (ghost betaChi_pos.le o hf) (observedSites Λ S) a b).toReal ≤
      256 * expense C n ^ 2 * G r ^ 2 * p) (i j : Fin 2) :
    A.moment (ghost betaChi_pos.le o hf) (observedSites Λ S) i j a b 2 ≤
      (256 * expense C n ^ 2) * (G r ^ 2)^2 * (H^25 * p +
        2 * (root r S a.val * root r S b.val)^13 / H) := by
  let g := ghost betaChi_pos.le o hf
  have hX := root_one hr S a.val
  have hY := root_one hr S b.val
  have hz := expense_one h.one hn
  by_cases hs' : a ∈ observedSites Λ S ∨ b ∈ observedSites Λ S
  · simp only [Channel.moment, A.cov_zero _ _ _ _ i j hs', abs_zero, zero_pow (by decide : 2 ≠ 0),
      MeasureTheory.integral_zero]
    positivity
  have hax : a.val ∉ S := fun he => hs' (.inl ((mem_observedSites Λ S a).mpr he))
  have hby : b.val ∉ S := fun he => hs' (.inr ((mem_observedSites Λ S b).mpr he))
  let X := move a.val (box (room r n S a.val))
  let Y := move b.val (box (room r n S b.val))
  let D := outside Λ X Y
  have hxy : (room r n S a.val : ℝ) + 1 + room r n S b.val < dist a.val b.val := by
    have h₁ : (room r n S a.val : ℝ) ≤ r := Nat.cast_le.mpr (room_le ..)
    have h₂ : (room r n S b.val : ℝ) ≤ r := Nat.cast_le.mpr (room_le ..)
    linarith only [h₁,h₂,hab]
  have ht : observedSites Λ S ⊆ D := outside_subset (room_free hr hn hax) (room_free hr hn hby)
  have hoD : o ∈ D := ht ((mem_observedSites Λ S o).mpr hS)
  have hd : Split g D (observedSites Λ X) :=
    ghost_split o hf (fun _ hu _ hv => apart hxy hu hv) hoD
  have huh : a ∈ observedSites Λ X := (mem_observedSites ..).mpr (center_mem ..)
  have hw' : b ∉ observedSites Λ X := fun h => by
    have hh' := apart hxy ((mem_observedSites ..).mp h) (center_mem ..)
    exact hh'.not_ge (by rw [dist_self]; exact zero_le_one)
  have h₁ := ghost_estimate hμ h ha o hf A hoD hA hE he hr hn hs hax hv hm
    (fun _ hz => (mem_filter.mp hz).2.1) i
  have h₂ := ghost_estimate hμ h ha o hf A hoD hA hE he hr hn hs hby hv' hm'
    (fun _ hz => (mem_filter.mp hz).2.2) j
  have hP : 0 < G r ^ 2 := sq_pos_of_pos (h.pos r)
  have hc := zero_lt_one.trans_le hz
  have h₈ := (A.two_roots g (observedSites Λ S) ht hd huh hw'
    (P := expense C n * (G r^2)^4 * root r S a.val^84)
    (Q := expense C n * (G r^2)^4 * root r S b.val^84)
    (by positivity) (by positivity) (h₁.trans_eq (by ring)) (h₂.trans_eq (by ring))).trans_eq
      (show _ = 256 * expense C n^2 * (G r^2)^8 * (root r S a.val * root r S b.val)^84 by ring)
  have hb : Bounded (fun z : (↥Λ → Spin 2) × (ι → ℝ) =>
      A.cov g (observedSites Λ S) z.1 z.2 i j a b) :=
    ⟨(A.cov_cont g _ i j a b).measurable, 2, fun _ => A.cov_bound g _ _ _ i j a b⟩
  have h₃ : A.moment g (observedSites Λ S) i j a b 1 ≤ 256 * expense C n^2 * G r^2 * p := by
    have h₄ := A.first g (observedSites Λ S) i j a b
    linarith only [h₄,hq,show 0 ≤ (misses g (observedSites Λ S) a b).toReal from ENNReal.toReal_nonneg]
  rw [A.moment_joint] at h₃ h₈ ⊢
  simp only [pow_one] at h₃
  exact covariance_cost _ hb (by positivity) hP hh (one_le_mul_of_one_le_of_one_le hX hY)
    hp hp' h₃ h₈

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
