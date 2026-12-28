module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
import Mathlib.Tactic.FieldSimp

/-! A pair of arbitrary white tables may repeat sites within and
across the two tables. Grouping the squared amplitudes by site
leaves only the total price and the expected mass of avoiding walks. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Window.Prediction (Profile)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

namespace General

variable {Λ S U V : Finset Site} {c : Site} {r n : ℕ} {C ν D M Z H : ℝ}
    {K L R : Type} [Fintype K] [Fintype L] [Fintype R]
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem charge (A : Channel ↥Λ K) (hu : U ⊆ Λ)
    (ha : ∀ i, (A.atSite i).val ∈ U) (he : ∀ x, A.price x ≤ Z)
    {F : Site → ℝ} (hf : ∀ x ∈ U, 0 ≤ F x) :
    (∑ i, A.amp i ^ 2 * F (A.atSite i).val) ≤ Z * (∑ x ∈ U, F x) := by
  have hd : ∀ i ∈ (univ : Finset K), (A.atSite i).val ∈ U := fun i _ => ha i
  rw [← sum_fiberwise_of_maps_to (g := fun i => (A.atSite i).val) hd,mul_sum]
  refine sum_le_sum fun x hx => ?_
  let z : ↥Λ := ⟨x,hu hx⟩
  have hs : univ.filter (fun i => (A.atSite i).val = x) = (univ.filter fun i => A.atSite i = z) := by
    refine filter_congr fun i _ => ?_
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he z) (hf _ hx))
  rw [Channel.price,sum_mul]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have he' : (A.atSite i).val = x := congrArg (Subtype.val : ↥Λ → Site) (mem_filter.mp hi).2
  rw [he']

theorem charge_two (A : Channel ↥Λ K) (B : Channel ↥Λ L)
    (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (ha : ∀ i, (A.atSite i).val ∈ U) (hb : ∀ j, (B.atSite j).val ∈ V)
    (he : ∀ x, A.price x ≤ Z) (hg : ∀ y, B.price y ≤ Z) (hz : 0 ≤ Z)
    {F : Site → Site → ℝ} (hf : ∀ x ∈ U, ∀ y ∈ V, 0 ≤ F x y) :
    (∑ i, ∑ j, (A.amp i * B.amp j)^2 * F (A.atSite i).val (B.atSite j).val) ≤
      Z^2 * (∑ x ∈ U, ∑ y ∈ V, F x y) := by
  simp only [mul_pow,mul_assoc,← mul_sum]
  calc
    _ ≤ Z * ∑ x ∈ U, ∑ j, B.amp j^2 * F x (B.atSite j).val :=
      charge A hu ha he (F := fun x => ∑ j, B.amp j^2 * F x (B.atSite j).val)
        (fun x hx => sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hf x hx _ (hb j)))
    _ ≤ Z * ∑ x ∈ U, Z * ∑ y ∈ V, F x y :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => charge B hv hb hg (hf x hx)) hz
    _ = _ := by rw [← mul_sum,← mul_assoc,sq]

def raw (μ : ProbabilityMeasure (SpinConfiguration 2)) (Λ S : Finset Site)
    (ν H : ℝ) (n r : ℕ) (x y : Site) :=
  H^(n+1) * miss μ S x y Λ + Overlap.kernel ν r S x y ^ Overlap.exponent ν / H

theorem raw_nonneg (hμ : IsFreeBoundaryState betaChi μ) (hh : 1 ≤ H)
    (x y : Site) : 0 ≤ raw μ Λ S ν H n r x y :=
  add_nonneg (mul_nonneg (by positivity) (miss_bounds hμ _ _ _ _).1)
    (div_nonneg (Real.rpow_nonneg (Overlap.kernel_nonneg ..) _) (by positivity))

theorem raw_sum (hr : 1 ≤ r) (hl : 1/2 ≤ ν) (hu : ν < 3/4)
    (hv : U ⊆ move c (box (7*r))) (hh : 1 ≤ H)
    {k : ℕ} (hs : ∃ R : Finset (Site × Site), S = R.biUnion rect ∧ R.card ≤ k) :
    (∑ x ∈ U, ∑ y ∈ U, raw μ Λ S ν H n r x y) ≤
      H^(n+1) * (∑ x ∈ U, ∑ y ∈ U, miss μ S x y Λ) + Overlap.cost ν k * (r:ℝ)^6 / H := by
  obtain ⟨R,rfl,hk⟩ := hs
  simp only [raw,sum_add_distrib,← mul_sum,← sum_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (Overlap.kernel_sum hr hl hu hv hk)
    (zero_le_one.trans hh))

variable (A : Channel ↥Λ K) (B : Channel ↥Λ L) (Y : Channel ↥Λ R)

theorem price {h k : ℝ} (ha : ∀ x, A.price x ≤ Z) (hb : ∀ x, B.price x ≤ Z)
    (hy : ∀ x, Y.price x ≤ Z)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (hk : k ∈ Set.Icc (0:ℝ) 1) (x : ↥Λ) :
    (A.join (B.line Y h k)).price x ≤ 3*Z := by
  rw [Channel.price_join,Channel.line,Channel.price_join,Channel.price_scale,
    Channel.price_scale, Real.sq_sqrt hh.1,Real.sq_sqrt hk.1]
  refine (add_le_add (ha x)
    (add_le_add ((mul_le_of_le_one_left (B.price_nonneg x) hh.2).trans (hb x))
      ((mul_le_of_le_one_left (Y.price_nonneg x) hk.2).trans (hy x)))).trans_eq ?_
  ring

theorem nonneg (h k : ℝ) (ha : ∀ i, 0 ≤ A.amp i) (hb : ∀ i, 0 ≤ B.amp i)
    (hy : ∀ i, 0 ≤ Y.amp i) (i) :
    0 ≤ (A.join (B.line Y h k)).amp i := by
  rcases i with i | i | i
  · exact ha i
  · exact mul_nonneg (Real.sqrt_nonneg _) (hb i)
  exact mul_nonneg (Real.sqrt_nonneg _) (hy i)

local notation "g" => freeGraph betaChi_pos.le Λ
local notation "T" => observedSites Λ S

theorem total {F : Site → Site → ℝ} (hu : U ⊆ Λ)
    (hB : ∀ i, (B.atSite i).val ∈ U) (hY : ∀ i, (Y.atSite i).val ∈ U)
    (hb : ∀ x, B.price x ≤ Z) (hy : ∀ x, Y.price x ≤ Z) (hz : 0 ≤ Z)
    {P h k : ℝ} (hp : 0 ≤ P) (hf : ∀ x y, 0 ≤ F x y)
    (hc : ∀ i j, (A.join (B.line Y h k)).moment g T
      (B.color i) (Y.color j) (B.atSite i) (Y.atSite j) 2 ≤
        P * F (B.atSite i).val (Y.atSite j).val) :
    A.total B Y g T h k ≤ P * (Z^2 * (∑ x ∈ U, ∑ y ∈ U, F x y)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (charge_two B Y hu hu hB hY hb hy hz (F := F) (fun x _ y _ => hf x y)) hp)
  rw [Channel.total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm P]
  exact mul_le_mul_of_nonneg_left (hc i j) (sq_nonneg _)

def factor (C ν D M : ℝ) :=
  Overlap.pairCost C ν (3*M*D^2) * D^4 * M^2 / 2

theorem factor_nonneg (hc : 1 ≤ C) : 0 ≤ factor C ν D M :=
  div_nonneg (mul_nonneg (mul_nonneg (Overlap.pairCost_pos hc ..).le (by positivity))
    (by positivity)) (by norm_num)

theorem sum_bound (a : Calibration μ D C ν) (hM : 0 ≤ M)
    (hA : ∀ i, 0 ≤ A.amp i) (hB : ∀ i, 0 ≤ B.amp i) (hY : ∀ i, 0 ≤ Y.amp i)
    (ha : ∀ x, A.price x ≤ M / boxSum μ r)
    (hb : ∀ x, B.price x ≤ M / boxSum μ r)
    (hy : ∀ x, Y.price x ≤ M / boxSum μ r)
    (hl : ∀ i, (B.atSite i).val ∈ U) (hu : ∀ i, (Y.atSite i).val ∈ U)
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (hx : U ⊆ move c (box (7*r))) (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1)) :
    A.info B Y g T ≤ factor C ν D M / ((r:ℝ)+1)^6 *
      (∑ x ∈ U, ∑ y ∈ U, raw μ Λ S ν H n r x y) := by
  let G := fun t => D * Window.Prediction.magnetic μ t
  have hz := boxSum_pos a.free r
  have hd := zero_lt_one.trans_le a.one
  have hE : 0 ≤ 3*M*D^2 := by positivity
  have hg (t : ℕ) : boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2 := by
    unfold G
    rw [Window.Prediction.volume a.free]
    exact le_mul_of_one_le_left (boxSum_pos a.free t).le (one_le_pow₀ a.one)
  have hi : U ⊆ Λ := by
    intro x h
    exact hv (in_cube.mpr ((in_cube.mp (hx h)).trans (by
      exact_mod_cast (show 7*r ≤ 20*r by omega))))
  let P := Overlap.pairCost C ν (3*M*D^2) * (G r^2)^2
  let F := raw μ Λ S ν H n r
  have hp : 0 ≤ P := mul_nonneg (Overlap.pairCost_pos a.profile.one ..).le (sq_nonneg _)
  have he : A.info B Y g T ≤ P * ((M / boxSum μ r)^2 * (∑ x ∈ U, ∑ y ∈ U, F x y)) / 2 := by
    refine A.info_le B Y g T (fun h h' k k' => ?_)
    have ht (x : ↥Λ) : (A.join (B.line Y h k)).price x ≤
        3*M*D^2 / (((r:ℝ)+1)^3 * G r^2) := by
      unfold G
      rw [Window.Prediction.volume a.free]
      exact (price A B Y ha hb hy h' k' x).trans_eq (by field_simp)
    refine total A B Y hi hl hu hb hy (div_nonneg hM hz.le) hp
      (raw_nonneg a.free hh) fun i j => ?_
    exact pair a.free a.profile a.upper hg _ (nonneg A B Y h k hA hB hY)
      hE ht hr hv (B.color i) (Y.color j) _ _ (hx (hl i)) (hx (hu j)) hh hn
  refine he.trans_eq ?_
  unfold P G factor
  rw [mul_pow D (Window.Prediction.magnetic μ r),Window.Prediction.magnetic_sq a.free]
  unfold F
  field_simp

/-- Bound the total information by just one sum of ordinary
miss probabilities and a summable face and diagonal cost. -/
theorem comparison (a : Calibration μ D C ν) (hM : 0 ≤ M)
    (hA : ∀ i, 0 ≤ A.amp i) (hB : ∀ i, 0 ≤ B.amp i) (hY : ∀ i, 0 ≤ Y.amp i)
    (ha : ∀ x, A.price x ≤ M / boxSum μ r)
    (hb : ∀ x, B.price x ≤ M / boxSum μ r)
    (hy : ∀ x, Y.price x ≤ M / boxSum μ r)
    (hl : ∀ i, (B.atSite i).val ∈ U) (hu : ∀ i, (Y.atSite i).val ∈ U)
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (hx : U ⊆ move c (box (7*r))) (hh : 1 ≤ H) (hn : 1 ≤ (n:ℝ) * (Overlap.exponent ν-1))
    {k : ℕ} (hs : ∃ R : Finset (Site × Site), S = R.biUnion rect ∧ R.card ≤ k) :
    A.info B Y g T ≤ factor C ν D M / ((r:ℝ)+1)^6 *
      (H^(n+1) * (∑ x ∈ U, ∑ y ∈ U, miss μ S x y Λ) + Overlap.cost ν k * (r:ℝ)^6 / H) := by
  exact (sum_bound (S := S) A B Y a hM hA hB hY ha hb hy hl hu hr hv hx hh hn).trans
    (mul_le_mul_of_nonneg_left (raw_sum hr a.profile.lower a.profile.upper hx hh hs)
      (div_nonneg (factor_nonneg a.profile.one) (by positivity)))

end General

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
