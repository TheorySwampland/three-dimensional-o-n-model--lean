module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Journey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The explicit potentials of a large cell as averages over the choices
of a small one. For each choice only moves by whole small cells remain. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (Tree.combine)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The moves of a cell with lower corner o. -/
@[expose] def legAt (n m : ℕ) (e : Fin 3 → Bool) (o : Site) (j : Fin 3) : Ω → ℝ :=
  lane e (outerRim n m e) ((2*n+1)*(2*m+1)) j (stage (first (Tree.combine n m))
    (fun k => o k - first (Tree.combine n m) k) j.val) (o j - first (Tree.combine n m) j)

theorem gen_coarse (n m : ℕ) (j : Fin 3) (σ : Ω) : gen (Tree.combine n m) j σ =
    ∑ q : Triple n, (((box n).card:ℝ)^3)⁻¹*∑ i : Choice m, (64*((box m).card:ℝ)^3)⁻¹*
      (turnGen (Tree.combine n m) i.1 j σ -
        legAt n m i.1 (node (2*m+1) (base i) fun k => total3 q k - n) j σ) := by
  have h : gen (Tree.combine n m) j σ = blend (Tree.combine n m) fun e o =>
      turnGen (Tree.combine n m) e j σ - legAt n m e o j σ := by
    refine sum_congr rfl fun i _ => congrArg (fun y => (64*((box (Tree.combine n m)).card:ℝ)^3)⁻¹*
      (turnGen (Tree.combine n m) i.1 j σ - y)) ?_
    simp only [legGen,legAt,outerRim,combine_cast,width_combined]
    rfl
  rw [h,blend_coarse]
  rfl

theorem leg_route (n m : ℕ) (i : Choice m) (p : Site) (σ : Ω) :
    ∑ j, nabla ((2*n+1)*(2*m+1)) j (legAt n m i.1 (node (2*m+1) (base i) fun k => p k - n) j) σ =
      route i.1 (outerRim n m i.1) ((2*n+1)*(2*m+1)) (first (Tree.combine n m))
        (fun k => bias i k + (2*m+1 : ℕ)*p k) σ := by
  have h : (fun k => node (2*m+1) (base i) (fun k => p k - n) k - first (Tree.combine n m) k) =
      fun k => bias i k + (2*m+1 : ℕ)*p k := by
    funext k
    simp only [node,first_combine,bias]
    ring
  refine sum_congr rfl fun j _ => ?_
  have hj := congrFun h j
  unfold legAt
  rw [h,hj]

/-- The whole difference for one choice, up to moves by whole cells. -/
@[expose] def rest (n m : ℕ) (i : Choice m) (p : Site) (σ : Ω) : ℝ :=
  ∑ j, nabla ((2*n+1)*(2*m+1)) j (fun σ => signOf (p j)*∑ u ∈ passed n (before n p j) j (p j),
    corner (2*m+1) i.1 (base i) (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)) σ

theorem soft_choice (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (m : ℕ) (i : Choice m) (p : Site), 1 ≤ m → (∀ k, |p k| ≤ 3*n) →
      Soft ν ((2*n+1)*(2*m+1)) (60*((2*n+1)*(2*m+1))) C fun σ =>
        ∑ j, nabla ((2*n+1)*(2*m+1)) j (turnGen (Tree.combine n m) i.1 j) σ -
          route i.1 (outerRim n m i.1) ((2*n+1)*(2*m+1)) (first (Tree.combine n m))
            (fun k => bias i k + (2*m+1 : ℕ)*p k) σ -
          ∑ j, nabla ((2*n+1)*(2*m+1)) j (fun σ => ∑ u ∈ front n j,
            (turnGen m i.1 j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) -
              legGen m i j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ))) σ + rest n m i p σ := by
  obtain ⟨C₁,hC₁,h₁⟩ := soft_turn hν n
  obtain ⟨C₂,hC₂,h₂⟩ := soft_path hν n
  obtain ⟨C₃,hC₃,h₃⟩ := soft_short hν n
  obtain ⟨C₄,hC₄,h₄⟩ := soft_whole hν n
  refine ⟨fun k => C₁ k + C₂ k + C₃ k + C₄ k,fun k => by
    have := hC₁ k; have := hC₂ k; have := hC₃ k; have := hC₄ k; positivity,fun m i p hm hp => ?_⟩
  let S := (2*n+1)*(2*m+1)
  have hR : 8*S ≤ 60*S := Nat.mul_le_mul_right _ (by norm_num)
  have h := ((((h₁ m i.1 hm).mono hR fun k _ => le_rfl).sub (h₂ m i p hm hp)).sub
    ((h₃ m i hm).mono hR fun k _ => le_rfl)).sub (h₄ m i p hm hp)
  refine h.congr fun σ => ?_
  have e₁ : ∑ j, nabla S j (shortLeg n m i j) σ = route i.1 (outerRim n m i.1) S
      (first (Tree.combine n m)) (bias i) σ := rfl
  have e₂ (X Y : Fin 3 → Ω → ℝ) : ∑ j, nabla S j (fun σ => X j σ - Y j σ) σ =
      ∑ j, nabla S j (X j) σ - ∑ j, nabla S j (Y j) σ := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold nabla; ring
  have e₃ : ∑ j, nabla S j (fun σ => ∑ u ∈ front n j,
      (turnGen m i.1 j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) -
        legGen m i j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ))) σ =
      ∑ j, nabla S j (fun σ => ∑ u ∈ front n j,
        turnGen m i.1 j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)) σ -
      ∑ j, nabla S j (fun σ => ∑ u ∈ front n j,
        legGen m i j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)) σ := by
    rw [← e₂]
    simp only [sum_sub_distrib]
  have e₄ := e₂ (fun j => turnGen (Tree.combine n m) i.1 j) fun j σ => ∑ u ∈ front n j,
    turnGen m i.1 j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)
  have e₅ := e₂ (fun j => shortLeg n m i j) fun j σ => ∑ u ∈ front n j,
    legGen m i j (StatisticalMechanics.shift (node (2*m+1) 0 u) σ)
  rw [e₁] at e₅
  unfold rest
  rw [e₃,e₄,e₅]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
