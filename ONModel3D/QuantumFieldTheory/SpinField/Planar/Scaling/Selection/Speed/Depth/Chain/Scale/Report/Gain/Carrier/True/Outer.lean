module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Grid
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translations and supports of the corner combinations. The sum of the
averaged readings over a block of cells is a function of the spins near
its faces, up to moments of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem logZ_shift (v : Site) (B : Finset Site) (σ : Ω) : logZ B (StatisticalMechanics.shift v σ) = logZ (move v B) σ := by
  unfold logZ
  rw [← integral_movePattern (N := 2) v B]
  simp only [weight_move]

theorem move_cuboid (v a b : Site) : move v (cuboid a b) = cuboid (v+a) (v+b) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    have hy' := Fintype.mem_piFinset.mp hy
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have := mem_Ioo.mp (hy' j)
    change v j + y j ∈ Ioo (v j + a j) (v j + b j)
    rw [mem_Ioo]
    omega
  · intro h
    refine mem_map.mpr ⟨x-v,Fintype.mem_piFinset.mpr fun j => ?_,add_sub_cancel v x⟩
    have := mem_Ioo.mp (Fintype.mem_piFinset.mp h j)
    rw [Pi.add_apply,Pi.add_apply] at this
    rw [mem_Ioo,Pi.sub_apply]
    omega

theorem wedge_shift (e : Fin 3 → Bool) (l r t v : Site) (σ : Ω) :
    wedge e l r t (StatisticalMechanics.shift v σ) = wedge e (v+l) (v+r) (v+t) σ := by
  refine sum_congr rfl fun h _ => congrArg (sign h * ·) ?_
  rw [logZ_shift,span,move_cuboid]
  refine congrArg (logZ · σ) (congrArg₂ cuboid (funext fun j => ?_) (funext fun j => ?_)) <;>
    simp only [Pi.add_apply,ends] <;> split_ifs <;> rfl

theorem corner_shift (s : ℕ) (e : Fin 3 → Bool) (l v : Site) (σ : Ω) :
    corner s e l (StatisticalMechanics.shift v σ) = corner s e (v+l) σ := by
  rw [corner_wedge,corner_wedge,wedge_shift]
  refine congrFun (congrArg₂ (wedge e (v+l)) (funext fun j => ?_) (funext fun j => ?_)) σ
  · simp only [Pi.add_apply]
    ring
  · simp only [Pi.add_apply,reach]
    split_ifs <;> ring

/-- Only the lattice planes through the faces are read. -/
theorem logZ_depends (a b : Site) :
    DependsOn (logZ (cuboid a b)) {x : Site | ∃ j, x j = a j ∨ x j = b j} := by
  intro σ τ h
  have hf (x : Site) (hx : x ∈ cuboid a b ∨ ∃ j, x j = a j ∨ x j = b j) (η : Pattern 2 (cuboid a b)) :
      fillRegion (cuboid a b) σ η x = fillRegion (cuboid a b) τ η x := by
    by_cases hi : x ∈ cuboid a b
    · simp only [fillRegion,dite_eq_left hi]
    · simp only [fillRegion,dite_eq_right hi]
      exact h x (hx.resolve_left hi)
  unfold logZ
  refine congrArg Real.log (integral_congr_ae (.of_forall fun η => ?_))
  rw [weight_fill,weight_fill]
  refine congrArg (fun t => Real.exp (betaChi * t)) (sum_congr rfl fun e he => ?_)
  have hin (x : Site) : x ∈ cuboid a b ↔ ∀ j, a j < x j ∧ x j < b j := by
    simp only [cuboid,Fintype.mem_piFinset,mem_Ioo]
  have hnear (x : Site) (i : Fin 3) (hx : x ∈ cuboid a b ∨ x + Pi.single i 1 ∈ cuboid a b) :
      (x ∈ cuboid a b ∨ ∃ j, x j = a j ∨ x j = b j) ∧
        (x + Pi.single i 1 ∈ cuboid a b ∨ ∃ j, (x + Pi.single i 1 : Site) j = a j ∨
          (x + Pi.single i 1 : Site) j = b j) := by
    have hs : (x + Pi.single i 1 : Site) i = x i + 1 := by simp
    have ho (j : Fin 3) (hj : j ≠ i) : (x + Pi.single i 1 : Site) j = x j := by simp [hj]
    rcases hx with hx | hx
    · refine ⟨.inl hx,?_⟩
      have h₁ := (hin x).mp hx
      by_cases hb : x i + 1 = b i
      · exact .inr ⟨i,.inr (hs.trans hb)⟩
      · refine .inl ((hin _).mpr fun j => ?_)
        have := h₁ j
        by_cases hj : j = i
        · subst j
          rw [hs]
          omega
        · rwa [ho j hj]
    · refine ⟨?_,.inl hx⟩
      have h₁ := (hin _).mp hx
      by_cases hb : x i = a i
      · exact .inr ⟨i,.inl hb⟩
      · refine .inl ((hin _).mpr fun j => ?_)
        have := h₁ j
        by_cases hj : j = i
        · subst j
          rw [hs] at this
          omega
        · rwa [ho j hj] at this
  obtain ⟨h₁,h₂⟩ := hnear e.1 e.2 (mem_incident.mp he)
  rw [hf _ h₁]
  exact congrArg (fun z => inner ℝ _ (z : Spin 2).val) (hf _ h₂ η)

theorem wedge_depends (e : Fin 3 → Bool) (l r t : Site) :
    DependsOn (wedge e l r t) {x : Site | ∃ j, x j = l j ∨ x j = r j ∨ x j = t j} := by
  intro σ τ h
  refine sum_congr rfl fun g _ => congrArg (sign g * ·) (logZ_depends _ _ fun x hx => h x ?_)
  obtain ⟨j,hj⟩ := hx
  refine ⟨j,?_⟩
  simp only [ends] at hj
  split_ifs at hj <;> tauto

/-- All orientations, half steps and shifts of one averaged reading. -/
abbrev Choice (m : ℕ) := (Fin 3 → Bool) × (Fin 3 → Bool) × ↥(box m) × ↥(box m) × ↥(box m)

@[expose] def base {m : ℕ} (i : Choice m) : Site := start m i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2

@[expose] def blend (m : ℕ) (F : (Fin 3 → Bool) → Site → ℝ) : ℝ :=
  ∑ i : Choice m, (64 * ((box m).card:ℝ)^3)⁻¹ * F i.1 (base i)

theorem reading_blend (m : ℕ) (σ : Ω) : reading m σ = blend m fun e o => corner (2*m+1) e o σ := by
  simp only [reading,blend,base,Fintype.sum_prod_type,mul_sum]

theorem base_bound {m : ℕ} (i : Choice m) (j : Fin 3) : |base i j| ≤ 4*m+1 := by
  have h (u : ↥(box m)) : -(m:ℤ) ≤ u.val j ∧ u.val j ≤ m :=
    (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp u.property j
  have h₁ := h i.2.2.1
  have h₂ := h i.2.2.2.1
  have h₃ := h i.2.2.2.2
  rw [base,start,abs_le]
  split_ifs <;> omega

theorem blend_weight (m : ℕ) : ∑ _i : Choice m, |(64 * ((box m).card:ℝ)^3)⁻¹| = 1 := by
  have hc : (0:ℝ) < (box m).card := by
    exact_mod_cast card_pos.mpr ⟨0,(Critical.mem_box_norm).mpr (by simp)⟩
  rw [sum_const,card_univ,abs_of_pos (by positivity),nsmul_eq_mul]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
  push_cast
  field_simp
  norm_num

theorem tame_blend {ν : ProbabilityMeasure Ω} {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) (m : ℕ)
    {F : (Fin 3 → Bool) → Site → Ω → ℝ} (h : ∀ i : Choice m, Tame ν.toMeasure C (F i.1 (base i))) :
    Tame ν.toMeasure C fun σ => blend m fun e o => F e o σ := by
  have hs := Tame.sum univ hC (blend_weight m).le (F := fun i : Choice m => F i.1 (base i))
    fun i _ => h i
  simp only [one_mul] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
