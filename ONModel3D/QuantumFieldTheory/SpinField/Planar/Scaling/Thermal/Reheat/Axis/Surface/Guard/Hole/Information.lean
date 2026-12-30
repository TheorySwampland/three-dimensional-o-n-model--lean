module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A calibrated profile controls the panel prices throughout one
thermal window. Flatness gives a uniform comparison away from the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Window.Bridge hiding miss miss_at miss_bounds Calibration
open Equator.Window.Bridge.General (charge_two price nonneg)
open Equator.Window.Ramp (Panel truth)
open Equator.Window.Ramp.White (labels)
open Equator.Arm.Opening.Guard (Flat)
open Equator.Arm.Opening.Guard.Hole (Sides cube_grow kernel_far far)
open Detect.Window.Bridge (miss miss_bounds)
open Detect.Window.Bridge.Overlap (tax)

variable {β : ℝ} [Detect.Coupling β] {Λ J S U V : Finset Site} {o : Site} {r n : ℕ}
    {C ν D M Z H c X : ℝ} {G : ℕ → ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

def raw (β : ℝ) [Detect.Coupling β] (μ : ProbabilityMeasure (SpinConfiguration 2)) (Λ S : Finset Site)
    (ν H : ℝ) (n r : ℕ) (x y : Site) :=
  H^(n+1) * miss β μ S x y Λ + Overlap.kernel ν r S x y ^ Overlap.exponent ν / H

theorem raw_nonneg (hμ : Detect.Row β μ) (hh : 1 ≤ H)
    (x y : Site) : 0 ≤ raw β μ Λ S ν H n r x y :=
  add_nonneg (mul_nonneg (by positivity) (miss_bounds hμ _ _ _ _).1)
    (div_nonneg (Real.rpow_nonneg (Overlap.kernel_nonneg ..) _) (by positivity))

def factor (C ν D M : ℝ) :=
  Overlap.pairCost C ν (tax*(3*M*D^2)) * D^4 * M^2 / 2

theorem factor_nonneg (hc : 1 ≤ C) : 0 ≤ factor C ν D M :=
  div_nonneg (mul_nonneg (mul_nonneg (Overlap.pairCost_pos hc ..).le (by positivity))
    (by positivity)) (by norm_num)

structure Calibration (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C ν : ℝ) (G : ℕ → ℝ) (r : ℕ) : Prop where
  free : Detect.Row β μ
  one : 1 ≤ D
  profile : Equator.Window.Prediction.Profile G C ν
  upper : ∀ t ≤ r, Dose.arm β (box t) 0 ≤ G t
  scale : ∀ t ≤ r, G t = D * Equator.Window.Prediction.magnetic μ t

section Split

variable {K L R : Type} [Fintype K] [Fintype L] [Fintype R]
variable (A : Channel ↥Λ K) (B : Channel ↥Λ L) (Y : Channel ↥Λ R)
local notation "g" => freeGraph (le_of_lt (Detect.coupling_pos β)) Λ
local notation "T" => observedSites Λ S

theorem split_total {F : Site → Site → ℝ} (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (hB : ∀ i, (B.atSite i).val ∈ U) (hY : ∀ i, (Y.atSite i).val ∈ V)
    (hb : ∀ x, B.price x ≤ Z) (hy : ∀ x, Y.price x ≤ Z) (hz : 0 ≤ Z)
    {P h k : ℝ} (hp : 0 ≤ P) (hf : ∀ x y, 0 ≤ F x y)
    (hc : ∀ i j, (A.join (B.line Y h k)).moment g T
      (B.color i) (Y.color j) (B.atSite i) (Y.atSite j) 2 ≤
        P * F (B.atSite i).val (Y.atSite j).val) :
    A.total B Y g T h k ≤ P * (Z^2 * (∑ x ∈ U, ∑ y ∈ V, F x y)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (charge_two B Y hu hv hB hY hb hy hz (F := F) (fun x _ y _ => hf x y)) hp)
  rw [Channel.total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm P]
  exact mul_le_mul_of_nonneg_left (hc i j) (sq_nonneg _)

theorem split_bound (a : Calibration β μ D C ν G r) (hM : 0 ≤ M)
    (hA : ∀ i, 0 ≤ A.amp i) (hB : ∀ i, 0 ≤ B.amp i) (hY : ∀ i, 0 ≤ Y.amp i)
    (ha : ∀ x, A.price x ≤ M / boxSum μ r)
    (hb : ∀ x, B.price x ≤ M / boxSum μ r)
    (hy : ∀ x, Y.price x ≤ M / boxSum μ r)
    (hl : ∀ i, (B.atSite i).val ∈ U) (hu : ∀ i, (Y.atSite i).val ∈ V)
    (hr : 1 ≤ r) (hv : move o (box (20*r)) ⊆ Λ)
    (hU : U ⊆ move o (box (7*r))) (hV : V ⊆ move o (box (7*r)))
    (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1)) :
    A.info B Y g T ≤ factor C ν D M / ((r:ℝ)+1)^6 *
      (∑ x ∈ U, ∑ y ∈ V, raw β μ Λ S ν H n r x y) := by
  have hz := a.free.boxSum_pos r
  have hd := zero_lt_one.trans_le a.one
  have hE : 0 ≤ 3*M*D^2 := by positivity
  have hg (t : ℕ) (ht : t ≤ r) : boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2 := by
    rw [a.scale t ht,Detect.Window.Prediction.volume a.free]
    exact le_mul_of_one_le_left (a.free.boxSum_pos t).le (one_le_pow₀ a.one)
  have hi : move o (box (7*r)) ⊆ Λ := by
    intro x h
    exact hv (in_cube.mpr ((in_cube.mp h).trans (by
      exact_mod_cast (show 7*r ≤ 20*r by omega))))
  let P := Overlap.pairCost C ν (tax*(3*M*D^2)) * (G r^2)^2
  let F := raw β μ Λ S ν H n r
  have hp : 0 ≤ P := mul_nonneg (Overlap.pairCost_pos a.profile.one ..).le (sq_nonneg _)
  have he : A.info B Y g T ≤ P * ((M / boxSum μ r)^2 * (∑ x ∈ U, ∑ y ∈ V, F x y)) / 2 := by
    refine A.info_le B Y g T (fun h h' k k' => ?_)
    have ht (x : ↥Λ) : (A.join (B.line Y h k)).price x ≤
        3*M*D^2 / (((r:ℝ)+1)^3 * G r^2) := by
      rw [a.scale r le_rfl,Detect.Window.Prediction.volume a.free]
      exact (price A B Y ha hb hy h' k' x).trans_eq (by field_simp)
    refine split_total A B Y (hU.trans hi) (hV.trans hi) hl hu hb hy (div_nonneg hM hz.le) hp
      (raw_nonneg a.free hh) fun i j => ?_
    exact pair a.free a.profile a.upper hg _ (nonneg A B Y h k hA hB hY)
      hE ht hr hv (B.color i) (Y.color j) _ _ (hU (hl i)) (hV (hu j)) hh hn
  refine he.trans_eq ?_
  unfold P factor
  rw [a.scale r le_rfl]
  rw [mul_pow D (Equator.Window.Prediction.magnetic μ r),Detect.Window.Prediction.magnetic_sq a.free]
  unfold F
  field_simp

end Split

variable {L : ℝ} {Y Y' : Panel}

theorem raw_split (hl : 1/2 ≤ ν) (hu : ν < 3/4) (s : Sides o r c U V)
    (hc : 0 < c) (hc' : c ≤ 1) (hJ : Flat J) (hh : 1 ≤ H) :
    (∑ x ∈ U, ∑ y ∈ V, raw β μ Λ J ν H n r x y) ≤
      H^(n+1) * (∑ x ∈ U, ∑ y ∈ V, miss β μ J x y Λ) + (U.card * V.card : ℝ) * (far c ν / H) := by
  have hz : 0 < H := zero_lt_one.trans_le hh
  have he : (U.card * V.card : ℝ) * (far c ν / H) = ∑ _x ∈ U, ∑ _y ∈ V, far c ν / H := by
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [he,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (kernel_far hl hu hc hc' hJ (s.above x hx) (s.below y hy)) hz.le)

/-- The noise unit X is free, up to a bound by the susceptibility of the cube. -/
theorem information (a : Calibration β μ D C ν G r) (hL : 0 < L) (hx : 0 < X)
    (hX : boxSum μ r ≤ L * X) (s : Sides o r c U V)
    (hY : Y.Fits U L) (hY' : Y'.Fits V L) (hr : 1 ≤ r) (hc : 0 < c) (hc' : c ≤ 1)
    (hJ : Flat J) (hs : J ⊆ Λ) (hv : move o (box (20*r)) ⊆ Λ)
    (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1)) :
    excess (XY.freeLaw β Λ) X Y.read (truth J) Y'.read ≤
      factor C ν D (2*L^2) / ((r:ℝ)+1)^6 *
        (H^(n+1) * (∑ x ∈ U, ∑ y ∈ V, miss β μ J x y Λ) +
          (U.card * V.card : ℝ) * (far c ν / H)) := by
  have hz := a.free.boxSum_pos r
  have hU := s.left.trans (cube_grow (show r ≤ 7*r by omega))
  have hV := s.right.trans (cube_grow (show r ≤ 7*r by omega))
  have hi : move o (box (7*r)) ⊆ Λ := (cube_grow (by omega)).trans hv
  have l : Y.support ⊆ Λ := hY.1.trans (hU.trans hi)
  have u : Y'.support ⊆ Λ := hY'.1.trans (hV.trans hi)
  have hd : Disjoint Y.support Y'.support := ((s.apart hr hc).mono_left hY.1).mono_right hY'.1
  have h0 : ∀ j ∈ (∅ : Finset Equator.Window.Ramp.White.Tag), j.1 ∈ Λ := by simp
  have hf := (Layout.of_table ∅ X h0).excess_eq
    (Layout.of_panel Y X l) (Layout.of_panel Y' X u)
    XY.aligned (Detect.coupling_pos β).le hs (disjoint_empty_left _) (disjoint_empty_left _) (tags_apart hd)
  rw [tags_read,tags_read,show labels J ∅ = truth J by simp [labels]] at hf
  change excess (volumeLaw β Λ 0 XY.aligned) _ _ _ _ ≤ _
  rw [hf]
  have hm : 2 * (L / X) ≤ 2 * L^2 / boxSum μ r := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hx hz).mpr ?_) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hX hL.le).trans_eq (by ring)
  refine (split_bound (S := J) (U := U) (V := V) (o := o) (n := n) (H := H)
    (table ∅ X h0) (panel Y X l) (panel Y' X u) a
    (by positivity) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _)
    (fun x => (table_price h0 hx ⟨by simp,fun _ => by simpa using hL.le⟩ x).trans hm)
    (fun x => (panel_price Y _ l hx hL.le hY x).trans hm)
    (fun x => (panel_price Y' _ u hx hL.le hY' x).trans hm)
    (fun i => hY.1 i.1.property) (fun i => hY'.1 i.1.property) hr hv hU hV hh hn).trans ?_
  exact mul_le_mul_of_nonneg_left
    (raw_split a.profile.lower a.profile.upper s hc hc' hJ hh)
    (div_nonneg (factor_nonneg a.profile.one) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole
end
