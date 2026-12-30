module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The explicit potentials of the translation differences between the
letter cell and the averaged reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- One move of the start cell. -/
theorem lane_step (e : Fin 3 → Bool) (t : Site) (S : ℕ) (j : Fin 3) (x : Site) (c : ℤ) (σ : Ω) :
    wedge e x (fun k => x k + S) t σ -
        wedge e (update x j (x j + c)) (fun k => update x j (x j + c) k + S) t σ + nabla S j (lane e t S j x c) σ =
      wedge e (jump S j + x) (jump S j + update (fun k => x k + S) j (x j + c)) (jump S j + t) σ -
        wedge e (jump S j + x) (jump S j + update (fun k => x k + S) j (x j + c)) t σ := by
  let b : Site := update (fun k => x k + S) j (x j + S + c)
  have h₁ : wedge e x b t σ = wedge e x (fun k => x k + S) t σ + wedge e (update x j (x j + S)) b t σ := by
    rw [wedge_split e x b t j (x j + S) σ]
    refine congrArg (wedge e x · t σ + _) (funext fun k => ?_)
    by_cases hk : k = j
    · subst k
      simp
    · simp [b,update_of_ne hk]
  have h₂ : wedge e x b t σ = lane e t S j x c σ + wedge e (update x j (x j + c)) b t σ := by
    rw [wedge_split e x b t j (x j + c) σ,update_idem]
    rfl
  have h₃ : (fun k => update x j (x j + c) k + (S:ℤ)) = b := by
    funext k
    by_cases hk : k = j
    · subst k
      simp only [b,update_self]
      ring
    · simp [b,update_of_ne hk]
  have h₄ : jump S j + update (fun k => x k + S) j (x j + c) = b := by
    rw [jump_add,update_self,update_idem]
    refine congrArg (update _ j) ?_
    ring
  have h₅ : jump S j + x = update x j (x j + S) := jump_add S j x
  unfold nabla
  rw [h₃,lane,wedge_shift,h₄,h₅]
  unfold lane at h₂
  linear_combination h₂ - h₁

/-- The generator of the family. -/
@[expose] def gen (L : ℕ) (j : Fin 3) (σ : Ω) : ℝ :=
  ∑ i : Choice L, (64*((box L).card:ℝ)^3)⁻¹*(turnGen L i.1 j σ - legGen L i j σ)

theorem leg_step (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (L : ℕ) (i : Choice L) (j : Fin 3), 1 ≤ L → Tame ν.toMeasure C fun σ =>
      wedge i.1 (stage (first L) (bias i) j.val) (fun k => stage (first L) (bias i) j.val k + (2*L+1 : ℕ))
          (rimEnd i.1 (6*(2*L+1))) σ -
        wedge i.1 (stage (first L) (bias i) (j.val+1)) (fun k => stage (first L) (bias i) (j.val+1) k + (2*L+1 : ℕ))
          (rimEnd i.1 (6*(2*L+1))) σ + nabla (2*L+1) j (legGen L i j) σ := by
  obtain ⟨C,hC,hx⟩ := tame_out hν 4 7
  refine ⟨C,hC,fun L i j hL => ?_⟩
  let s := 2*L+1
  let x := stage (first L) (bias i) j.val
  let t := rimEnd i.1 (6*s)
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hsz : (s:ℤ) = 2*L+1 := by simp only [s]; push_cast; ring
  have hx' : stage (first L) (bias i) (j.val+1) = update x j (x j + bias i j) := stage_succ ..
  have hnx (k : Fin 3) := near_stage i j.val k
  have hj (k : Fin 3) : 0 ≤ jump s j k ∧ jump s j k ≤ s := by
    by_cases hk : k = j
    · subst k
      simp [jump]
    · simp [jump,hk]
  have hend (k : Fin 3) : -(2*(s:ℤ)) ≤ update (fun k => x k + s) j (x j + bias i j) k ∧
      update (fun k => x k + s) j (x j + bias i j) k ≤ 3*s := by
    by_cases hk : k = j
    · have h₁ : x j + bias i j = base i j := by
        simp only [x,stage_self,bias]
        ring
      have h₂ := near_base i j
      rw [hk,update_self,h₁]
      constructor <;> linarith only [h₂.1,h₂.2,hs₀]
    · have h₂ := hnx k
      rw [update_of_ne hk]
      constructor <;> linarith only [h₂.1,h₂.2,hs₀]
  have h := hx i.1 s (jump s j + x) (jump s j + update (fun k => x k + s) j (x j + bias i j))
    (jump s j + t) t (by omega) (fun k => by
      have h₁ := hj k
      have h₂ := hnx k
      rw [Pi.add_apply]
      push_cast
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hs₀]) (fun k => by
      have h₁ := hj k
      have h₂ := hend k
      rw [Pi.add_apply]
      push_cast
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hs₀]) (out_jump i.1 s j) (out_rim i.1 s)
  convert h using 2 with σ
  rw [← hsz,hx']
  have hg : legGen L i j = lane i.1 t s j x (bias i j) := by simp only [legGen,t,hsz]; rfl
  rw [hg]
  exact lane_step i.1 t s j x (bias i j) σ

private theorem telescope (f : ℕ → ℝ) : ∑ j : Fin 3, (f j.val - f (j.val+1)) = f 0 - f 3 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two]
  ring

/-- The family splits the difference of the letter cell and the reading. -/
theorem tame_family (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ L : ℕ, 1 ≤ L → Tame ν.toMeasure C fun σ => cell L σ - reading L σ - flux (2*L+1) (gen L) σ := by
  obtain ⟨C₁,hC₁,h₁⟩ := tame_beyond hν 9
  obtain ⟨C₂,hC₂,h₂⟩ := turn_step hν
  obtain ⟨C₃,hC₃,h₃⟩ := leg_step hν
  have hD (k : ℕ) : 0 ≤ C₁ k + 3*C₂ k + 3*C₃ k + C₁ k := by
    have := hC₁ k; have := hC₂ k; have := hC₃ k; positivity
  refine ⟨_,hD,fun L hL => ?_⟩
  let s := 2*L+1
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg _
  have hsz : (s:ℤ) = 2*L+1 := by simp only [s]; push_cast; ring
  let e₀ : Fin 3 → Bool := fun _ => true
  have h₀ (σ : Ω) : cell L σ = wedge e₀ (first L) (fun j => first L j + s) (fun _ => 3*L+2) σ := by
    refine sum_congr rfl fun h _ => congrArg (sign h * ·) ?_
    rw [region_cells]
    refine congrArg (logZ · σ) (congrArg₂ cuboid (funext fun j => ?_) (funext fun j => ?_))
    · simp only [Pi.zero_apply,step,ends,e₀,first,s,ite_true]
      split_ifs <;> push_cast <;> ring
    · simp only [Pi.zero_apply,e₀,ite_true]
      ring
  have a₁ := h₁ e₀ (first L) (fun j => first L j + s) (fun _ => 3*L+2) (rimEnd e₀ (6*s)) s (9*s)
    (by omega) le_rfl (fun j => by simp only [e₀,ite_true,first,s]; push_cast; omega)
    fun j => by simp only [e₀,ite_true,first,s,rimEnd]; push_cast; omega
  have hone (i : Choice L) : Tame ν.toMeasure (fun k => C₁ k + 3*C₂ k + 3*C₃ k + C₁ k) fun σ =>
      cell L σ - corner s i.1 (base i) σ -
        ∑ j, nabla s j (fun σ => turnGen L i.1 j σ - legGen L i j σ) σ := by
    have a₂ := Tame.sum (μ := ν.toMeasure) univ (w := fun _ : Fin 3 => (1:ℝ)) (W := 3) hC₂ (by simp)
      fun j _ => h₂ L i.1 j hL
    have a₃ := Tame.sum (μ := ν.toMeasure) univ (w := fun _ : Fin 3 => (1:ℝ)) (W := 3) hC₃ (by simp)
      fun j _ => h₃ L i j hL
    have hb (k : Fin 3) := near_base i k
    have a₄ := h₁ i.1 (base i) (fun k => base i k + s) (rimEnd i.1 (6*s)) (reach s i.1 (base i)) s (9*s)
      (by omega) le_rfl (fun j => by
        have := hb j
        dsimp only
        refine ⟨by omega,?_⟩
        simp only [rimEnd]
        push_cast
        split_ifs <;> constructor <;> linarith only [this.1,this.2,hs₀]) fun j => by
        dsimp only
        refine ⟨by omega,?_⟩
        simp only [reach]
        push_cast
        split_ifs <;> constructor <;> linarith only [hs₀]
    convert ((a₁.add a₂).add a₃).add a₄ using 2 with σ
    simp only [one_mul]
    have t₁ := telescope fun n => wedge (ori i.1 n) (first L) (fun k => first L k + (2*L+1 : ℕ))
      (rimEnd (ori i.1 n) (6*(2*L+1))) σ
    have t₂ := telescope fun n => wedge i.1 (stage (first L) (bias i) n)
      (fun k => stage (first L) (bias i) n k + (2*L+1 : ℕ)) (rimEnd i.1 (6*(2*L+1))) σ
    have h₅ : stage (first L) (bias i) 3 = base i := by
      rw [stage_three]
      funext k
      simp only [bias]
      ring
    rw [ori_zero,ori_three] at t₁
    rw [stage_zero,h₅] at t₂
    rw [h₀,corner_wedge]
    simp only [sum_sub_distrib,sum_add_distrib] at t₁ t₂ ⊢
    have h₆ : ∑ j, nabla s j (fun σ => turnGen L i.1 j σ - legGen L i j σ) σ =
        ∑ j, nabla s j (turnGen L i.1 j) σ - ∑ j, nabla s j (legGen L i j) σ := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by unfold nabla; ring
    rw [h₆]
    have hq (e : Fin 3 → Bool) : rimEnd e (6*((2*L+1 : ℕ):ℤ)) = rimEnd e (6*(2*L+1)) :=
      congrArg (rimEnd e) (congrArg (6*·) hsz)
    simp only [e₀,s,hq]
    linear_combination -t₁ - t₂
  have hs := Tame.sum univ hD (blend_weight L).le fun i _ => hone i
  simp only [one_mul] at hs
  convert hs using 2 with σ
  rw [reading_blend,blend]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  have hw := blend_weight L
  have hp : |(64 * ((box L).card:ℝ)^3)⁻¹| = (64 * ((box L).card:ℝ)^3)⁻¹ := abs_of_nonneg (by positivity)
  simp only [hp] at hw
  have hf : flux (2*L+1) (gen L) σ = ∑ i : Choice L, (64*((box L).card:ℝ)^3)⁻¹*
      ∑ j, nabla s j (fun σ => turnGen L i.1 j σ - legGen L i j σ) σ := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [nabla,gen]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hw,one_mul,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
