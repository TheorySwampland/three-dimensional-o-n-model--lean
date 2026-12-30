module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Power
import Mathlib.Tactic.Ring

/-! Sum the two local prediction estimates using the thickness of the
exact record. Volume cancels against the panel normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

open UniqueCFT.Entropy (cmi)
open Ramp.White (labels Tag)

private theorem risk_sum {H : ℝ} (h : Thin S Q) (hr : 1 ≤ r) (hh : 1 ≤ H)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move d (box (2*r))) (F : Site → Site → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, risk r S H F x y) ≤ H^25 * (∑ x ∈ U, ∑ y ∈ V, F x y)
      + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H := by
  let W := fun x => root r S x ^ 13
  let B := (125 + 4500 * Q) * (r:ℝ)^3
  have hw (x) : 0 ≤ W x := pow_nonneg (zero_le_one.trans (root_one hr _ _)) _
  have hz : 0 ≤ B := (sum_nonneg (s := U) fun x _ => hw x).trans (Equator.Prior.Sheet.root_sum h hr hu)
  have hm : (∑ x ∈ U, W x) * (∑ y ∈ V, W y) ≤ B^2 := by
    rw [sq]
    exact mul_le_mul (Equator.Prior.Sheet.root_sum h hr hu) (Equator.Prior.Sheet.root_sum h hr hv) (sum_nonneg fun y _ => hw y) hz
  simp only [risk,sum_add_distrib,← mul_sum,← sum_div,mul_pow]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (zero_le_one.trans hh))
  rw [sum_mul] at hm
  simpa only [W,B,mul_pow,mul_sum] using hm

theorem info (l : L.support ⊆ Λ) (u : R.support ⊆ Λ)
    {I : Type} [Fintype I] (B : Equator.Window.Bridge.Channel ↥Λ I)
    (a : Detect.Window.Bridge.Calibration β μ D C γ) (s : Scale D C γ N M m)
    (hr : 1 ≤ r) (hn : 2*r ≤ n) (hmass : (r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1)
    (hl : L.Fits (move c (box (2*r))) M) (hu : R.Fits (move d (box (2*r))) M)
    (hv₁ : move c (box (4*r)) ⊆ Λ) (hv₂ : move d (box (4*r)) ⊆ Λ)
    (hsep : ∀ x ∈ L.support, ∀ y ∈ R.support, ((r+n:ℕ):ℝ) < dist x y)
    (hb : ∀ i, 0 ≤ B.amp i) (hv : ∀ z, B.price z ≤ 2 * (M / boxSum μ r))
    (hd : 1 ≤ H) (ho : Thin S Q) :
    B.info (panel L (boxSum μ r) l) (panel R (boxSum μ r) u)
      (freeGraph a.free.pos.le Λ) (observedSites Λ S) ≤
      loss C D M m H (Real.exp (-(n:ℝ)*Thermal.m β)) Q := by
  let F := fun (_ _ : Site) => Real.exp (-(n:ℝ)*Thermal.m β)
  have hm : (∑ x ∈ L.support, ∑ y ∈ R.support, F x y) ≤
      (125*(r:ℝ)^3)^2 * Real.exp (-(n:ℝ)*Thermal.m β) := by
    simp only [F,sum_const,nsmul_eq_mul]
    rw [← mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (site_count hr hl.1) (site_count hr hu.1)
      (by positivity) (by positivity)) (Real.exp_pos _).le
  refine le_trans ?_ (cancel_volume (Real.exp_pos _).le hd hm)
  rw [show 2 * coefficient C D M m r = 4 * coefficient C D M m r / 2 by ring,
    div_mul_eq_mul_div]
  refine Channel.info_le _ _ _ _ _ fun h hh k hk => ?_
  unfold Channel.total
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    pair (S := S) l u B a s hr hn hmass hl hu hv₁ hv₂ hsep hb hv hh hk hd i j).trans ?_
  simp only [← mul_sum]
  rw [site_pair_sum,← mul_assoc,mul_comm (coefficient C D M m r)]
  exact mul_le_mul_of_nonneg_left (risk_sum ho hr hd hl.1 hu.1 F)
    (mul_nonneg (by norm_num) (coefficient_nonneg ..))

theorem separated (a : Detect.Window.Bridge.Calibration β μ D C γ) (s : Scale D C γ N M m)
    (hr : 1 ≤ r) (hn : 2*r ≤ n) (hmass : (r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1)
    (hl : L.Fits (move c (box (2*r))) M) (hu : R.Fits (move d (box (2*r))) M)
    (hv₁ : move c (box (4*r)) ⊆ Λ) (hv₂ : move d (box (4*r)) ⊆ Λ)
    (hsep : ∀ x ∈ L.support, ∀ y ∈ R.support, ((r+n:ℕ):ℝ) < dist x y)
    (hd : 1 ≤ H) (ho : Thin S Q) (hs : S ⊆ Λ) (σ : SpinConfiguration 2) :
    cmi (Ramp.White.H (volumeLaw β Λ 0 σ) (boxSum μ r)) L.read (truth S) R.read ≤
      loss C D M m H (Real.exp (-(n:ℝ)*Thermal.m β)) Q := by
  let X := boxSum μ r
  have hx := a.free.boxSum_pos r
  have l := hl.1.trans ((cube_mono (by omega)).trans hv₁)
  have u := hu.1.trans ((cube_mono (by omega)).trans hv₂)
  have he : Disjoint L.support R.support := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := hsep _ hx _ hy
    rw [dist_self] at h
    exact h.not_ge (Nat.cast_nonneg _)
  have hz : ∀ j ∈ (∅ : Finset Tag), j.1 ∈ Λ := by simp
  have hf := (Layout.of_table ∅ X hz).excess_eq (Layout.of_panel L X l)
    (Layout.of_panel R X u) σ a.free.pos.le hs (by simp) (by simp) (tags_apart he)
  rw [tags_read,tags_read,show labels S ∅ = truth S by simp [labels]] at hf
  rw [cmi_excess _ _ (Ramp.read_disjoint he)]
  refine hf.trans_le ?_
  have hh : Limited ∅ M := ⟨by simp,by simpa using s.price⟩
  exact info l u (Bridge.table ∅ X hz) a s hr hn hmass hl hu hv₁ hv₂ hsep
    (fun _ => Real.sqrt_nonneg _) (table_price hz hx hh) hd ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
