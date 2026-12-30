module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One explicit path from the corner combination of the letter cells to
each shifted and turned one. Three turns are followed by three moves of
the start cell. Each step is a translation difference of an explicit
function, up to moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- The orientation after the first n turns. -/
@[expose] def ori (e : Fin 3 → Bool) (n : ℕ) : Fin 3 → Bool := fun k => if k.val < n then e k else true

/-- The start cell after the first n moves. -/
@[expose] def stage (x β : Site) (n : ℕ) : Site := fun k => if k.val < n then x k + β k else x k

@[expose] def rimEnd (e : Fin 3 → Bool) (Q : ℤ) : Site := fun j => if e j then Q else -Q

/-- The start cell of the letter combination. -/
@[expose] def first (L : ℕ) : Site := fun _ => -(L:ℤ)-1

@[expose] def bias {L : ℕ} (i : Choice L) : Site := fun k => base i k - first L k

theorem ori_zero (e : Fin 3 → Bool) : ori e 0 = fun _ => true := funext fun k => by simp [ori]
theorem ori_three (e : Fin 3 → Bool) : ori e 3 = e := funext fun k => by simp [ori,k.isLt]

theorem ori_self (e : Fin 3 → Bool) (j : Fin 3) : ori e j.val j = true := by simp [ori]

theorem ori_succ (e : Fin 3 → Bool) (j : Fin 3) : ori e (j.val+1) = update (ori e j.val) j (e j) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [ori]
  · have : k.val ≠ j.val := fun h => hk (Fin.ext h)
    rw [update_of_ne hk]
    simp only [ori]
    split_ifs <;> first | rfl | omega

theorem stage_zero (x β : Site) : stage x β 0 = x := funext fun k => by simp [stage]
theorem stage_three (x β : Site) : stage x β 3 = fun k => x k + β k := funext fun k => by simp [stage,k.isLt]
theorem stage_self (x β : Site) (j : Fin 3) : stage x β j.val j = x j := by simp [stage]

theorem stage_succ (x β : Site) (j : Fin 3) :
    stage x β (j.val+1) = update (stage x β j.val) j (stage x β j.val j + β j) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [stage]
  · have : k.val ≠ j.val := fun h => hk (Fin.ext h)
    rw [update_of_ne hk]
    simp only [stage]
    split_ifs <;> first | rfl | omega

@[expose] def turnGen (L : ℕ) (e : Fin 3 → Bool) (j : Fin 3) : Ω → ℝ :=
  if e j then fun _ => 0 else plate (ori e j.val) (rimEnd (ori e j.val) (6*(2*L+1))) j (-(6*(2*L+1)))
    (6*(2*L+1)) (first L) (fun k => first L k + (2*L+1 : ℕ)) (first L j)

@[expose] def legGen (L : ℕ) (i : Choice L) (j : Fin 3) : Ω → ℝ :=
  lane i.1 (rimEnd i.1 (6*(2*L+1))) (2*L+1) j (stage (first L) (bias i) j.val) (bias i j)

theorem near_first (L : ℕ) (k : Fin 3) : -((2*L+1 : ℕ):ℤ) ≤ first L k ∧ first L k ≤ 0 := by
  simp only [first]
  push_cast
  omega

theorem near_base {L : ℕ} (i : Choice L) (k : Fin 3) :
    -(2*((2*L+1 : ℕ):ℤ)) ≤ base i k ∧ base i k ≤ 2*((2*L+1 : ℕ):ℤ) := by
  have := abs_le.mp (base_bound i k)
  push_cast
  constructor <;> linarith only [this.1,this.2]

theorem near_stage {L : ℕ} (i : Choice L) (n : ℕ) (k : Fin 3) :
    -(2*((2*L+1 : ℕ):ℤ)) ≤ stage (first L) (bias i) n k ∧ stage (first L) (bias i) n k ≤ 2*((2*L+1 : ℕ):ℤ) := by
  have h₁ := near_first L k
  have h₂ := near_base i k
  have h₀ : (0:ℤ) ≤ ((2*L+1 : ℕ):ℤ) := Int.natCast_nonneg _
  simp only [stage,bias]
  split_ifs <;> constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₀]

theorem out_rim (e : Fin 3 → Bool) (s : ℕ) : Out e 4 7 s (rimEnd e (6*s)) := by
  intro j
  have h₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  simp only [rimEnd]
  push_cast
  split_ifs <;> constructor <;> linarith only [h₀]

theorem out_jump (e : Fin 3 → Bool) (s : ℕ) (i : Fin 3) : Out e 4 7 s (jump s i + rimEnd e (6*s)) := by
  intro j
  have h₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have h₁ : 0 ≤ jump s i j ∧ jump s i j ≤ s := by
    by_cases hj : j = i
    · subst j
      simp [jump]
    · simp [jump,hj]
  simp only [Pi.add_apply,rimEnd]
  push_cast
  split_ifs <;> constructor <;> linarith only [h₀,h₁.1,h₁.2]

variable {ν : ProbabilityMeasure Ω}

/-- One turn. -/
theorem turn_step (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (L : ℕ) (e : Fin 3 → Bool) (j : Fin 3), 1 ≤ L → Tame ν.toMeasure C fun σ =>
      wedge (ori e j.val) (first L) (fun k => first L k + (2*L+1 : ℕ))
          (rimEnd (ori e j.val) (6*(2*L+1))) σ -
        wedge (ori e (j.val+1)) (first L) (fun k => first L k + (2*L+1 : ℕ))
          (rimEnd (ori e (j.val+1)) (6*(2*L+1))) σ - nabla (2*L+1) j (turnGen L e j) σ := by
  obtain ⟨C,hC,hx⟩ := tame_plate hν 4 7
  refine ⟨C,hC,fun L e j hL => ?_⟩
  let s := 2*L+1
  let r : Site := fun k => first L k + (s:ℕ)
  let g := ori e j.val
  by_cases he : e j = true
  · have h₁ : ori e (j.val+1) = g := by rw [ori_succ,he,← ori_self e j,update_eq_self]
    have h₂ (σ : Ω) : nabla (2*L+1) j (turnGen L e j) σ = 0 := by simp [nabla,turnGen,he]
    simp only [h₁,h₂,sub_zero]
    simpa only [g,sub_self] using Tame.zero hC
  have hf : e j = false := by simpa using he
  have hg : ori e (j.val+1) = update g j false := by rw [ori_succ,hf]
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hsz : (s:ℤ) = 2*L+1 := by simp only [s]; push_cast; ring
  have ht₁ : update (rimEnd g (6*s)) j (6*s) = rimEnd g (6*s) := by
    have : rimEnd g (6*s) j = 6*s := by simp only [rimEnd,g,ori_self,ite_true]
    have h := update_eq_self j (rimEnd g (6*s))
    rwa [this] at h
  have ht₂ : update (rimEnd g (6*s)) j (-(6*s:ℤ)) = rimEnd (update g j false) (6*s) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [rimEnd]
    · simp [rimEnd,update_of_ne hk]
  have h₁ (σ : Ω) := turn_plate (e := g) (j := j) (ori_self e j) (first L) r (rimEnd g (6*s)) (-(6*s:ℤ)) (6*s) σ
  have hl : Near 4 s (first L) := fun k => by
    have := near_first L k
    push_cast
    constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  have hr : Near 4 s r := fun k => by
    have := near_first L k
    simp only [r]
    push_cast
    constructor <;> linarith only [this.1,this.2,hs₀,hsz]
  have hjj : jump s j j = s := by simp [jump]
  have hx₁ : jump s j j + first L j = r j := by rw [hjj]; simp only [r]; ring
  have hb := hx g s (first L) r (rimEnd g (6*s)) (jump s j + rimEnd g (6*s)) j (-(6*s:ℤ)) (jump s j j + -(6*s:ℤ))
    (6*s) (jump s j j + 6*s) (r j) (by omega) (fun k => by simp only [r]; omega) hl hr (out_rim g s)
    (out_jump g s j) (hr j) (by push_cast; constructor <;> linarith only [hs₀])
    (by rw [hjj]; push_cast; constructor <;> linarith only [hs₀])
    (by push_cast; constructor <;> linarith only [hs₀])
    (by rw [hjj]; push_cast; constructor <;> linarith only [hs₀])
  have hsame (t : Site) (p q x : ℤ) (σ : Ω) : plate g t j p q (jump s j + first L) (jump s j + r) x σ =
      plate g t j p q (first L) r x σ := by
    have hu (y : Site) (p : ℤ) : update (jump s j + y) j p = update y j p := by
      funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp [jump,hk]
    simp only [plate,band_wedge,hu]
  have hgen : turnGen L e j = plate g (rimEnd g (6*s)) j (-(6*s:ℤ)) (6*s) (first L) r (first L j) := by
    simp only [turnGen,hf,Bool.false_eq_true,ite_false,g,r,hsz]
    rfl
  convert hb using 2 with σ
  rw [hg,hgen,nabla,plate_shift,hsame,hx₁]
  have h₂ := h₁ σ
  rw [ht₁,ht₂] at h₂
  simp only [← hsz]
  linear_combination h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
