module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Prior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The explicit translation differences at two scales. Their difference
is again a translation difference by the large cell, and its potentials
have common moments as soon as the centred averaged reading has them. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (Tree.combine)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private theorem flux_nabla (S : ℕ) (G : Fin 3 → Ω → ℝ) (σ : Ω) : flux S G σ = ∑ j, nabla S j (G j) σ := rfl

theorem soft_family (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (B : ℕ → ℝ) (hB : ∀ k, 0 ≤ B k) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ (m : ℕ) (c : ℝ), 1 ≤ m →
      Tame ν.toMeasure B (fun σ => reading m σ - c) →
      Soft ν ((2*n+1)*(2*m+1)) (60*((2*n+1)*(2*m+1))) C fun σ =>
        flux ((2*n+1)*(2*m+1)) (gen (Tree.combine n m)) σ - ∑ u ∈ box n,
          flux (2*m+1) (gen m) (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) := by
  obtain ⟨C,hC,hx⟩ := soft_choice hν n
  let W := (4*((4*n : ℕ):ℝ)+4*n+3)^3
  have hW : 0 ≤ W := by positivity
  refine ⟨fun k => C k + 3*(W*B k),fun k => by have := hC k; have := hB k; positivity,?_⟩
  intro m c hm hr
  let s := 2*m+1
  let S := (2*n+1)*s
  let w := (((box n).card:ℝ)^3)⁻¹
  let v := (64*((box m).card:ℝ)^3)⁻¹
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hp (q : Triple n) (k : Fin 3) : |total3 q k| ≤ 3*n := by
    have h (a : ↥(box n)) := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp a.property k
    have h₁ := h q.1
    have h₂ := h q.2.1
    have h₃ := h q.2.2
    rw [abs_le]
    simp only [total3]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have hv₀ : 0 ≤ v := by positivity
  have hvs : ∑ _i : Choice m, v = 1 := by
    have h := blend_weight m
    rwa [show |(64*((box m).card:ℝ)^3)⁻¹| = v from abs_of_nonneg hv₀] at h
  have hws : ∑ _q : Triple n, |w| = 1 := by
    have hc : (0:ℝ) < (box n).card := by
      exact_mod_cast card_pos.mpr ⟨0,Critical.mem_box_norm.mpr (by simp)⟩
    rw [sum_const,card_univ,abs_of_pos (by positivity),nsmul_eq_mul]
    simp only [Fintype.card_prod,Fintype.card_coe]
    push_cast
    simp only [w]
    field_simp
  -- moves by whole cells after the average over the choices
  let Y (q : Triple n) (j : Fin 3) (σ : Ω) : ℝ := signOf (total3 q j)*
    ∑ u ∈ passed n (before n (total3 q) j) j (total3 q j),
      (reading m (StatisticalMechanics.shift (node s 0 u) σ) - c)
  have hbef (q : Triple n) (j k : Fin 3) : |before n (total3 q) j k| ≤ (4*n : ℕ) := by
    have := abs_le.mp (hp q k)
    rw [abs_le]
    simp only [before]
    push_cast
    split_ifs <;> constructor <;> linarith only [this.1,this.2,(Int.natCast_nonneg n)]
  have hp' (q : Triple n) (j : Fin 3) : |total3 q j| ≤ (4*n : ℕ) :=
    (hp q j).trans (by push_cast; linarith only [(Int.natCast_nonneg n)])
  have hY (q : Triple n) (j : Fin 3) : Supported (60*S) (Y q j) ∧
      Tame ν.toMeasure (fun k => W*B k) (Y q j) := by
    constructor
    · refine Supported.mul (Supported.sum _ fun u hu => ?_) _
      have hrs : Supported (5*s) fun σ => reading m σ - c :=
        (supported_reading m).sub ⟨measurable_const,⟨|c|,fun _ => le_rfl⟩,fun _ _ _ => rfl⟩
      refine supported_shift (V := (10*n+1)*s) hrs (fun k => ?_) (by
        simp only [S]
        nlinarith only [Nat.zero_le (n*s),Nat.zero_le s])
      have h := passed_size (hbef q j) (hp' q j) hu k
      simp only [node,Pi.zero_apply,zero_add,abs_mul,Nat.abs_cast]
      push_cast at h ⊢
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [h]) hs₀
    · have hcount : ∑ _u ∈ passed n (before n (total3 q) j) j (total3 q j), |signOf (total3 q j)| ≤ W := by
        rw [abs_signOf,sum_const,nsmul_eq_mul,mul_one]
        have h : (passed n (before n (total3 q) j) j (total3 q j)).card ≤ (box (2*(4*n)+2*n+1)).card :=
          card_le_card fun u hu => by
            refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun k => ?_
            have := abs_le.mp (passed_size (hbef q j) (hp' q j) hu k)
            push_cast at this ⊢
            exact this
        rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card] at h
        have h₁ : ((passed n (before n (total3 q) j) j (total3 q j)).card:ℝ) ≤
            ((2*(2*(4*n)+2*n+1)+1)^3 : ℕ) := by exact_mod_cast h
        refine h₁.trans_eq ?_
        simp only [W]
        push_cast
        ring
      have h := Tame.sum _ (w := fun _ => signOf (total3 q j)) hB hcount fun u _ =>
        hr.comp (shift_preserving hν (node s 0 u))
      convert h using 2 with σ
      exact mul_sum ..
  have hrest (q : Triple n) (σ : Ω) : ∑ i : Choice m, v*rest n m i (total3 q) σ =
      ∑ j, nabla S j (Y q j) σ := by
    simp only [rest,mul_sum (s := univ)]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hread (σ : Ω) : ∑ i : Choice m, v*(signOf (total3 q j)*
        ∑ u ∈ passed n (before n (total3 q) j) j (total3 q j),
          corner s i.1 (base i) (StatisticalMechanics.shift (node s 0 u) σ)) =
        signOf (total3 q j)*∑ u ∈ passed n (before n (total3 q) j) j (total3 q j),
          reading m (StatisticalMechanics.shift (node s 0 u) σ) := by
      simp only [reading_blend,blend,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
      simp only [v,s]
      ring
    simp only [nabla,mul_sub,sum_sub_distrib]
    rw [hread,hread]
    simp only [Y,sum_sub_distrib]
    ring
  have hsoft (q : Triple n) := (Soft.sum (ν := ν) (S := S) (R := 60*S) univ (w := fun _ : Choice m => v)
    (W := 1) hC (by simp only [abs_of_nonneg hv₀]; exact hvs.le) fun i _ => hx m i (total3 q) hm (hp q)).sub
      (Soft.sum (ν := ν) (S := S) (R := 60*S) univ (w := fun _ : Fin 3 => (1:ℝ)) (W := 3)
        (fun k => mul_nonneg hW (hB k)) (by simp) fun j _ => Soft.one (S := S) (hY q j).1 (hY q j).2
          (fun k => mul_nonneg hW (hB k)) j)
  have hall := Soft.sum (ν := ν) (S := S) (R := 60*S) univ (w := fun _ : Triple n => w) (W := 1)
    (fun k => by have := hC k; have := hB k; positivity) hws.le fun q _ => hsoft q
  refine (hall.congr fun σ => ?_).mono le_rfl fun k _ => by rw [one_mul,one_mul]
  -- the two sums of translation differences
  have e₁ : flux S (gen (Tree.combine n m)) σ = ∑ q : Triple n, w*∑ i : Choice m, v*
      (∑ j, nabla S j (turnGen (Tree.combine n m) i.1 j) σ - route i.1 (outerRim n m i.1) S
        (first (Tree.combine n m)) (fun k => bias i k + (s:ℕ)*total3 q k) σ) := by
    have hj (j : Fin 3) : nabla S j (gen (Tree.combine n m) j) σ = ∑ q : Triple n, w*∑ i : Choice m, v*
        (nabla S j (turnGen (Tree.combine n m) i.1 j) σ -
          nabla S j (legAt n m i.1 (node s (base i) fun k => total3 q k - n) j) σ) := by
      unfold nabla
      rw [gen_coarse,gen_coarse,← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [← mul_sub,← sum_sub_distrib]
      refine congrArg (w*·) (sum_congr rfl fun i _ => ?_)
      simp only [v]
      ring
    rw [flux_nabla]
    simp only [hj]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum,sum_comm]
    refine congrArg (w*·) (sum_congr rfl fun i _ => ?_)
    rw [← mul_sum,sum_sub_distrib]
    exact congrArg (fun y => v*(_ - y)) (leg_route n m i (total3 q) σ)
  have e₂ : ∑ u ∈ box n, flux s (gen m) (StatisticalMechanics.shift (node s 0 u) σ) =
      ∑ i : Choice m, v*∑ j, nabla S j (fun σ => ∑ u ∈ front n j,
        (turnGen m i.1 j (StatisticalMechanics.shift (node s 0 u) σ) -
          legGen m i j (StatisticalMechanics.shift (node s 0 u) σ))) σ := by
    simp only [flux_nabla]
    rw [sum_comm]
    simp only [nabla_block n s]
    simp only [mul_sum (s := univ)]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h (σ : Ω) : ∑ u ∈ front n j, gen m j (StatisticalMechanics.shift (node s 0 u) σ) =
        ∑ i : Choice m, v*∑ u ∈ front n j, (turnGen m i.1 j (StatisticalMechanics.shift (node s 0 u) σ) -
          legGen m i j (StatisticalMechanics.shift (node s 0 u) σ)) := by
      unfold gen
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (mul_sum ..).symm
    simp only [nabla,h,mul_sub,sum_sub_distrib]
    rfl
  have hw₁ : ∑ _q : Triple n, w = 1 := by
    rw [← hws]
    exact sum_congr rfl fun q _ => (abs_of_nonneg (by positivity)).symm
  have e₃ : ∑ u ∈ box n, flux s (gen m) (StatisticalMechanics.shift (node s 0 u) σ) =
      ∑ q : Triple n, w*∑ u ∈ box n, flux s (gen m) (StatisticalMechanics.shift (node s 0 u) σ) := by
    rw [← sum_mul,hw₁,one_mul]
  change flux S (gen (Tree.combine n m)) σ - ∑ u ∈ box n,
    flux s (gen m) (StatisticalMechanics.shift (node s 0 u) σ) = _
  rw [e₁,e₃,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sub,e₂]
  refine congrArg (w*·) ?_
  have h := hrest q σ
  simp only [one_mul]
  rw [← h,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
