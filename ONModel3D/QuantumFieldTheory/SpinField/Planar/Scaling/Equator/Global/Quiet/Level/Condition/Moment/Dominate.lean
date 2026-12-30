module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A uniform moment for the free information density observed in a
box with its field erased. The exterior may carry an arbitrarily large
nonnegative source. Only rotationally invariant tests are needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost cost_inner moved_inside cube_disjoint)
open Equator.Prior.Volume (Config)
open Equator.Prior.Sheet (cube_mono window window_region Thin chance order order_pos order_le
  powerCost powerCost_nonneg power_moment)
open Equator.Window.Ramp.Shell (Origin)
open Turn (ensemble tilted)

variable {ν : ProbabilityMeasure Config} {C Q : ℝ} {Λ : Finset Site} {a : ↥Λ → ℝ}
    {c : Site} {R : ℕ} {F : Config → ℝ}

theorem dominate (hR : 0 < R) (ha : 0 ≤ a)
    (hz : ∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → a i = 0)
    (hΛ : move c (box (40*R)) ⊆ Λ) (hc : 0 < C)
    (h : Cost betaChi (box (4*(10*R))) (box (10*R)) (cubeWall (4*(10*R))) C)
    (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (hl : DependsOn F (window c R : Set Site))
    (hr : ∀ z σ, F (rotate z σ) = F σ) :
    (∫ τ, F τ ∂(ensemble (tilted a)).toMeasure) ≤
      C * ∫ τ, F τ ∂(volumeLaw betaChi (move c (box (40*R))) 0 (exterior 0)).toMeasure := by
  obtain ⟨Ω,o,g,hΩ,ho,hi,hg,hg',he⟩ := Turn.extend ha
  have hs : window c R ⊆ Λ := (cube_mono (by omega)).trans hΛ
  rw [← he,rotate_integral hi hg (hs.trans hΩ) (fun h => ho (hs h)) hf hl hr (exterior 0)]
  have hh := h.move_by c
  rw [show 4*(10*R) = 40*R by omega] at hh
  refine Domination.graph_bound o hg (fun h => ho (hΛ h)) (fun i h =>
    (hg' i (hΛ h)).trans (hz _ h)) (hΛ.trans hΩ) (cube_mono (by omega))
    (map_subset_map.mpr sdiff_subset) ?_ (moved_inside _ (by omega)) hc hh hf hp
    (hl.mono (coe_subset.mpr (cube_mono (by omega))))
  have hd := cube_disjoint (show 1 ≤ 10*R by omega)
  rw [show 4*(10*R) = 40*R by omega] at hd
  exact (Finset.disjoint_map _).mpr hd

theorem reference_moment (hν : IsFreeBoundaryState betaChi ν) (hQ : 0 ≤ Q) :
    ∃ p B : ℝ, 1 < p ∧ p ≤ 2 ∧ 0 ≤ B ∧
    ∀ {R : ℕ} {c : Site} {Λ J P : Finset Site} {a : ↥Λ → ℝ}, 0 < R → 0 ≤ a →
      (∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → a i = 0) → move c (box (40*R)) ⊆ Λ →
      J ⊆ move c (box (4*R)) → Thin J Q → P ⊆ move c (box R) → Disjoint P J →
      let r := free (move c (box (40*R)))
      let S := window c R \ move c (box (4*R))
      (∫ σ, max (gain r J P S σ) 0 ^ p ∂(ensemble (tilted a)).toMeasure) ≤ B := by
  obtain ⟨o,_⟩ := Origin.choose hν zero_lt_one 1 2
  obtain ⟨L,hL,hl⟩ := cost_inner Current.bounded_twist
  obtain ⟨C,hC,h⟩ := chance o Q hQ
  have hδ := order_pos o
  have hδ' := order_le o
  have h₁ : order o < 1 := by linarith
  have hB := powerCost_nonneg hC hδ h₁
  refine ⟨1+order o,L * powerCost C (order o),by linarith,by linarith,by positivity,?_⟩
  intro R c Λ J P a hR ha hz hΛ hj hJ hp hd r S
  have hi : move c (box (4*R)) ⊆ window c R := cube_mono (by omega)
  have hp' : P ⊆ window c R := hp.trans (cube_mono (by omega))
  have hu : window c R ⊆ move c (box (40*R)) := cube_mono (by omega)
  have h₂ : move c (box (20*R)) ⊆ move c (box (40*R)) := cube_mono (by omega)
  have hw := ((window_region hR h₂ (exterior 0)) _ (Subset.refl _)).window
  have hs : S ⊆ window c R := sdiff_subset
  have ht := gain_tame hw (fun _ hk => free_fits _ (hk.trans hu)) (hj.trans hi) hp' hs
    (h _ hR h₂ (hj.trans hi) hJ hp hs (sdiff_disjoint.mono_right (cube_mono (by omega))) hd)
  have hc : Continuous fun σ => max (gain r J P S σ) 0 :=
    (gain_continuous r J P S).max continuous_const
  have hm := power_moment (ht.finite.sup (integrable_const (0:ℝ))) hc.measurable
    (fun _ => le_max_right _ _) hC hδ h₁ ht.event
  refine (dominate hR ha hz hΛ hL (hl _ (by omega))
    (hc.rpow_const fun _ => Or.inr (by positivity)) (fun _ => Real.rpow_nonneg
      (le_max_right _ _) _) ?_ ?_).trans (mul_le_mul_of_nonneg_left hm.2 hL.le)
  · intro σ τ he
    dsimp only
    rw [gain_depends r (union_subset (union_subset (hj.trans hi) hp') hs) he]
  intro z σ
  unfold r
  rw [gain_rotate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
