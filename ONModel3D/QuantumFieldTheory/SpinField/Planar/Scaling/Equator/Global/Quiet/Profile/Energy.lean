module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Rough
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zero-field energy of a source with a tail of fourth order. The cost
is a fixed power of the length on which the source is flat, in the unit
of the block spin at the reference width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos boxSum_pos boxSum_scale twoPoint_nonneg)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction.WallGate Stress.Fixed.Gap
open Sphere
open Sphere.Barrier (Spin.probe Spin.pair)
open Critical (slidingConstant slidingConstant_pos mem_box_norm)
open Critical.Cut (box_subset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Ω : Finset Site} {N l : ℕ} {A : ℝ}

private theorem kernel_le (hν : IsFreeBoundaryState betaChi ν) (o i j : ↥Ω) :
    Current.Twist.transverse Ω 0 i j ≤ twoPoint ν (j.val - i.val) := by
  have h := Spin.pair o (0 : Site → ℝ) (Pi.single i 1) (Pi.single j 1)
  rw [Probe.Box.pair_eq] at h
  have hp (x : ↥Ω) : Spin.probe (Pi.single x 1 : ↥Ω → ℝ) = fun z => XY.im (z x) := by
    funext z
    simp [Spin.probe,Pi.single_apply,ite_mul]
  rw [hp,hp] at h
  have he : (∑ x, ∑ y, (Pi.single i 1 : ↥Ω → ℝ) x * (Pi.single j 1 : ↥Ω → ℝ) y *
      Current.Twist.transverse Ω (fun k : ↥Ω => (0 : Site → ℝ) k.val) x y) =
      Current.Twist.transverse Ω 0 i j := by
    simp [Pi.single_apply,ite_mul]
    rfl
  rw [he] at h
  rw [h]
  exact Screen.Dose.K_le_free hν o (XY.freeCoupling_nonneg betaChi_pos.le _ _) le_rfl
    (le_refl (0 : Site → ℝ)) i j

private theorem boxes (hν : IsFreeBoundaryState betaChi ν) {m n : ℕ} (h : m ≤ n) :
    ∑ i : ↥Ω, ∑ j : ↥Ω, (if i.val ∈ box m then 1 else 0) * (if j.val ∈ box n then 1 else 0) *
      twoPoint ν (j.val - i.val) ≤ (box m).card * boxSum ν (2*n) := by
  have hin (i : Site) (hi : i ∈ box m) :
      (∑ j : ↥Ω, (if j.val ∈ box n then 1 else 0) * twoPoint ν (j.val - i)) ≤ boxSum ν (2*n) := by
    simp only [ite_mul,one_mul,zero_mul]
    rw [Finset.sum_coe_sort Ω (fun j => if j ∈ box n then twoPoint ν (j-i) else 0),
      ← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
      (Finset.subset_union_left (s₂ := box n)) |>.trans fun x hx => ?_)
      (fun x _ _ => twoPoint_nonneg hν _)).trans_eq
      (Finset.sum_map (box (2*n)) (Equiv.addRight i).toEmbedding fun x => twoPoint ν (x-i)) |>.trans_eq ?_
    · obtain ⟨_,hx⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_map.mpr ⟨x-i,mem_box_norm.mpr ?_,sub_add_cancel x i⟩
      have hi' := (mem_box_norm.mp hi).trans (Nat.cast_le.mpr h : (m:ℝ) ≤ n)
      push_cast
      linarith only [norm_sub_le x i,mem_box_norm.mp hx,hi']
    · exact Finset.sum_congr rfl fun x _ => congrArg (twoPoint ν) (add_sub_cancel_right x i)
  have hp := (boxSum_pos hν (2*n)).le
  calc
    _ = ∑ i : ↥Ω, (if i.val ∈ box m then 1 else 0) *
        ∑ j : ↥Ω, (if j.val ∈ box n then 1 else 0) * twoPoint ν (j.val - i.val) := by
      simp only [mul_assoc,Finset.mul_sum]
    _ ≤ ∑ i : ↥Ω, (if i.val ∈ box m then boxSum ν (2*n) else 0) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · next hi => rw [one_mul]; exact hin _ hi
      · rw [zero_mul]
    _ = ∑ i ∈ Ω.filter (· ∈ box m), boxSum ν (2*n) := by
      rw [Finset.sum_coe_sort Ω (fun i => if i ∈ box m then boxSum ν (2*n) else 0),
        ← Finset.sum_filter]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        fun x hx => (Finset.mem_filter.mp hx).2)) hp

private theorem volume_le {n : ℕ} (hn : 0 < n) : ((box n).card : ℝ) ≤ 27 * (n:ℝ)^3 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Pressure.box_card]
  push_cast
  calc
    (2*(n:ℝ)+1)^3 ≤ (3*(n:ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith only [h]) 3
    _ = _ := by ring

private theorem ordered (hν : IsFreeBoundaryState betaChi ν) (hN : 0 < N) (hl : 0 < l)
    {k r : ℕ} (h : k ≤ r) :
    ∑ i : ↥Ω, ∑ j : ↥Ω, (if i.val ∈ box (2^k*(l*N)) then 1 else 0) *
      (if j.val ∈ box (2^r*(l*N)) then 1 else 0) * twoPoint ν (j.val - i.val) ≤
      108 * slidingConstant * (l:ℝ)^5 * ((N:ℝ)^3 * boxSum ν N) * ((8:ℝ)^k * 8^r) := by
  have hS := slidingConstant_pos
  have hx := boxSum_pos hν N
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hp (t : ℕ) : 0 < 2^t*(l*N) := by positivity
  have hb := boxSum_scale hν hN (show N ≤ 2*(2^r*(l*N)) from
    (Nat.le_mul_of_pos_left N (by positivity : 0 < 2*(2^r*l))).trans_eq (by ring))
  rw [div_le_iff₀ (by positivity)] at hb
  refine (boxes hν (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))).trans ?_
  refine (mul_le_mul (volume_le (hp k)) hb (boxSum_pos hν _).le (by positivity)).trans ?_
  have h₄ : ((2:ℝ)^k)^3 * ((2:ℝ)^r)^2 ≤ 8^k * 8^r := by
    rw [← pow_mul,← pow_mul,mul_comm k,mul_comm r,pow_mul,pow_mul]
    refine mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) r)
      (by positivity) (by positivity)
  calc
    _ = 108 * slidingConstant * (l:ℝ)^5 * ((N:ℝ)^3 * boxSum ν N) *
        (((2:ℝ)^k)^3 * ((2:ℝ)^r)^2) := by
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ (by positivity)

private theorem pairwise (hν : IsFreeBoundaryState betaChi ν) (hN : 0 < N) (hl : 0 < l) (k r : ℕ) :
    ∑ i : ↥Ω, ∑ j : ↥Ω, (if i.val ∈ box (2^k*(l*N)) then 1 else 0) *
      (if j.val ∈ box (2^r*(l*N)) then 1 else 0) * twoPoint ν (j.val - i.val) ≤
      108 * slidingConstant * (l:ℝ)^5 * ((N:ℝ)^3 * boxSum ν N) * ((8:ℝ)^k * 8^r) := by
  rcases le_total k r with h | h
  · exact ordered hν hN hl h
  · rw [Finset.sum_comm,mul_comm ((8:ℝ)^k)]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans_le
      (ordered (Ω := Ω) hν hN hl h)
    rw [mul_comm (ite (j.val ∈ _) _ _),← Threshold.twoPoint_neg hν,neg_sub]

/-- A function of fourth order is a sum of boxes with geometric weights. -/
private theorem layer {M : ℕ} (hM : 0 < M) (J : ℕ) {x : Site} (hx : x ∈ box (2^J*M)) :
    ((1 + ‖x‖/M)^4)⁻¹ ≤ 16 * ∑ k ∈ Finset.range (J+1),
      (1/16:ℝ)^k * (if x ∈ box (2^k*M) then 1 else 0) := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hs (J : ℕ) : 0 ≤ ∑ k ∈ Finset.range (J+1),
      (1/16:ℝ)^k * (if x ∈ box (2^k*M) then 1 else 0) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (ite_nonneg zero_le_one le_rfl)
  have hq : 0 ≤ ‖x‖/M := by positivity
  induction J with
  | zero =>
    rw [pow_zero,one_mul] at hx
    simp only [zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,ite_eq_left hx]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right hq))).trans (by norm_num)
  | succ J ih =>
    rw [Finset.sum_range_succ]
    by_cases h : x ∈ box (2^J*M)
    · refine (ih h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by norm_num))
      exact mul_nonneg (by positivity) (ite_nonneg zero_le_one le_rfl)
    · have hn : ((2:ℝ)^J) ≤ ‖x‖/M := by
        rw [le_div_iff₀ hM']
        exact_mod_cast (not_le.mp fun he => h (mem_box_norm.mpr he)).le
      rw [ite_eq_left hx,mul_one]
      calc
        ((1 + ‖x‖/M)^4)⁻¹ ≤ (((2:ℝ)^J)^4)⁻¹ := inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (hn.trans (le_add_of_nonneg_left zero_le_one)) 4)
        _ = 16 * (1/16:ℝ)^(J+1) := by
          rw [← pow_mul,mul_comm J,pow_mul,pow_succ,one_div,inv_pow]
          norm_num
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hs J)) (by norm_num)

private theorem exchange {ι α : Type} [Fintype α] (s : Finset ι) (p : ι → ℝ) (c : ι → α → ℝ)
    (T : α → α → ℝ) :
    ∑ i, ∑ j, (∑ k ∈ s, p k * c k i) * (∑ r ∈ s, p r * c r j) * T i j =
      ∑ k ∈ s, ∑ r ∈ s, p k * p r * ∑ i, ∑ j, c k i * c r j * T i j := by
  simp_rw [Finset.sum_mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring))))

theorem energy (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N l : ℕ} {Ω : Finset Site} (_ : ↥Ω) {g : ↥Ω → ℝ} {A : ℝ},
      0 < N → 0 < l → 0 ≤ g → 0 ≤ A → (∀ i, g i ≤ A * ((1 + ‖i.val‖/(l*N : ℕ))^4)⁻¹) →
      Probe.Box.pair 0 g g ≤ C * A^2 * (l:ℝ)^5 * (Report.unit ν N)^2 := by
  have hS := slidingConstant_pos
  refine ⟨1024*(108*slidingConstant),by positivity,?_⟩
  intro N l Ω o g A hN hl hg hA h
  have hx := boxSum_pos hν N
  have hM : 0 < l*N := Nat.mul_pos hl hN
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, ∀ i : ↥Ω, i.val ∈ box (2^J*(l*N)) := by
    obtain ⟨m,hm⟩ := (Set.finite_range fun i : ↥Ω => ‖i.val‖).bddAbove
    obtain ⟨J,hJ⟩ := exists_nat_ge m
    refine ⟨J,fun i => mem_box_norm.mpr ((hm ⟨i,rfl⟩).trans (hJ.trans (Nat.cast_le.mpr ?_)))⟩
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hM)
  let c (k : ℕ) (i : ↥Ω) : ℝ := if i.val ∈ box (2^k*(l*N)) then 1 else 0
  let I := Finset.range (J+1)
  have hw (i : ↥Ω) : g i ≤ 16*A * ∑ k ∈ I, (1/16:ℝ)^k * c k i :=
    (h i).trans ((mul_le_mul_of_nonneg_left (layer hM J (hJ i)) hA).trans_eq (by ring))
  have hn (i : ↥Ω) : 0 ≤ ∑ k ∈ I, (1/16:ℝ)^k * c k i :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (ite_nonneg zero_le_one le_rfl)
  have hgeo : ∑ k ∈ I, (1/2:ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : 0 ≤ (1/2:ℝ)^(J+1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith only [this]
  let D := 108 * slidingConstant * (l:ℝ)^5 * ((N:ℝ)^3 * boxSum ν N)
  have hD : 0 ≤ D := by positivity
  rw [Probe.Box.pair_eq]
  calc
    _ ≤ ∑ i, ∑ j, (16*A * ∑ k ∈ I, (1/16:ℝ)^k * c k i) * (16*A * ∑ r ∈ I, (1/16:ℝ)^r * c r j) *
        twoPoint ν (j.val - i.val) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (mul_le_mul (hw i) (hw j) (hg j) (mul_nonneg (by positivity) (hn i)))
        (kernel_le hν o i j) (Current.Twist.transverse_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) (hn i)) (mul_nonneg (by positivity) (hn j)))
    _ = (16*A)^2 * ∑ k ∈ I, ∑ r ∈ I, (1/16:ℝ)^k * (1/16:ℝ)^r *
        ∑ i, ∑ j, c k i * c r j * twoPoint ν (j.val - i.val) := by
      rw [← exchange,Finset.mul_sum Finset.univ _ ((16*A)^2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum Finset.univ _ ((16*A)^2)]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (16*A)^2 * ∑ k ∈ I, ∑ r ∈ I, (1/16:ℝ)^k * (1/16:ℝ)^r * (D * ((8:ℝ)^k * 8^r)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (pairwise hν hN hl k r) (by positivity)) (by positivity)
    _ = (16*A)^2 * (D * ((∑ k ∈ I, (1/2:ℝ)^k) * ∑ r ∈ I, (1/2:ℝ)^r)) := by
      congr 1
      rw [Finset.sum_mul_sum,Finset.mul_sum I _ D]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum I _ D]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show (1/2:ℝ) = 1/16*8 by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ (16*A)^2 * (D * (2*2)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul hgeo hgeo
        (Finset.sum_nonneg fun k _ => by positivity) (by norm_num)) hD) (by positivity)
    _ = _ := by
      rw [Report.unit,Real.sq_sqrt (by positivity)]
      dsimp only [D]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
