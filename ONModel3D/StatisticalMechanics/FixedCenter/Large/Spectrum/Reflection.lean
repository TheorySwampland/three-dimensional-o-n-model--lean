module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Mirror
import Mathlib.Tactic.Linarith

/-! Reflections of a finite quotient of the cubic lattice through a plane of
sites or a plane between sites, continuity/pressure-reverse.md, lines
52–60. Each bond is shared between the two sides, and bonds joining a site
to its mirror image give the positive part of the action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace Classical

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

/-- The step in a positive lattice direction. -/
def step (p : Site →+ T) (i : Fin 3) : T := p (Pi.single i 1)

/-- A reflection normal to the direction `d`, with the share of every bond
carried by the chosen side. -/
structure Mirror (p : Site →+ T) (d : Fin 3) where
  map : T → T
  involutive : Function.Involutive map
  lateral : ∀ t i, i ≠ d → map (t + step p i) = map t + step p i
  normal : ∀ t, map (t + step p d) = map t - step p d
  half : Set T
  cover : ∀ t, t ∈ half ∨ map t ∈ half
  fixed : ∀ t, t ∈ half → map t ∈ half → map t = t
  share : T → Fin 3 → ℝ
  inside : ∀ t i, share t i ≠ 0 → t ∈ half ∧ t + step p i ∈ half
  lateral_share : ∀ t i, i ≠ d → share t i + share (map t) i = 1
  normal_share : ∀ t, t + step p d ≠ map t → share t d + share (map t - step p d) d = 1
  joined_share : ∀ t, t + step p d = map t → share t d + share (map t - step p d) d = 0

def bond (p : Site →+ T) (η : T → Spin N) (t : T) (i : Fin 3) : ℝ :=
  ⟪(η t).val,(η (t + step p i)).val⟫_ℝ

omit [Fintype T] in
theorem continuous_bond (p : Site →+ T) (t : T) (i : Fin 3) :
    Continuous fun η : T → Spin N => bond p η t i :=
  (continuous_subtypeVal.comp (continuous_apply t)).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp (continuous_apply (t + step p i)))

namespace Mirror

variable {d : Fin 3} (R : Mirror p d)

/-- The action carried by one side. -/
def part (η : T → Spin N) : ℝ := ∑ t, ∑ i, R.share t i * bond p η t i

theorem continuous_part : Continuous (R.part (N := N)) :=
  continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_bond p t i)

theorem dependsOn_part : DependsOn (R.part (N := N)) R.half := by
  intro η ζ h
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : R.share t i = 0
  · rw [hs,zero_mul,zero_mul]
  · obtain ⟨h1,h2⟩ := R.inside t i hs
    rw [bond,bond,h t h1,h _ h2]

def equiv : T ≃ T := R.involutive.toPerm

omit [Fintype T] in
theorem equiv_apply (t : T) : R.equiv t = R.map t := rfl

/-- The products across the plane. -/
def joint (η : T → Spin N) : ℝ :=
  ∑ t, if t + step p d = R.map t then ⟪(η t).val,(η (R.map t)).val⟫_ℝ else 0

theorem energy_eq (η : T → Spin N) :
    torusEnergy p η = R.part η + R.part (η ∘ R.map) + R.joint η := by
  have hl (i : Fin 3) (hi : i ≠ d) : ∑ t, bond p η t i =
      ∑ t, R.share t i * bond p η t i + ∑ t, R.share t i * bond p (η ∘ R.map) t i := by
    have h : ∑ t, R.share t i * bond p (η ∘ R.map) t i =
        ∑ t, R.share (R.map t) i * bond p η t i := by
      rw [← R.equiv.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [equiv_apply,bond,Function.comp_apply,Function.comp_apply,R.lateral _ _ hi,
        R.involutive]
      rfl
    rw [h,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← add_mul,R.lateral_share t i hi,one_mul]
  have hn : ∑ t, bond p η t d = ∑ t, R.share t d * bond p η t d +
      ∑ t, R.share t d * bond p (η ∘ R.map) t d + R.joint η := by
    let e : T ≃ T := R.equiv.trans (Equiv.subRight (step p d))
    have h : ∑ t, R.share t d * bond p (η ∘ R.map) t d =
        ∑ t, R.share (R.map t - step p d) d * bond p η t d := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      change R.share (R.map t - step p d) d * bond p (η ∘ R.map) (R.map t - step p d) d = _
      have h1 : R.map (R.map t - step p d) = t + step p d := by
        rw [← R.normal,R.involutive]
      rw [bond,Function.comp_apply,Function.comp_apply,h1,sub_add_cancel,R.involutive,
        real_inner_comm]
      rfl
    rw [h,joint,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hj : t + step p d = R.map t
    · rw [ite_eq_left hj,← add_mul,R.joined_share t hj,zero_mul,zero_add,bond,hj]
    · rw [ite_eq_right hj,← add_mul,R.normal_share t hj,one_mul,add_zero]
  have hs (f : T → Fin 3 → ℝ) : ∑ t, ∑ i, f t i =
      ∑ t, f t d + ∑ i ∈ Finset.univ.erase d, ∑ t, f t i := by
    rw [Finset.sum_comm,← Finset.add_sum_erase _ _ (Finset.mem_univ d)]
  change ∑ t, ∑ i, bond p η t i = _
  rw [part,part,hs,hs,hs,hn,
    Finset.sum_congr rfl (fun i hi => hl i (Finset.ne_of_mem_erase hi)),Finset.sum_add_distrib]
  ring

/-- The two kinds of sites on the chosen side which are joined to their images. -/
def Tied : T × Bool → Prop
  | (t,true) => t ∈ R.half ∧ t + step p d = R.map t
  | (t,false) => R.map t ∉ R.half ∧ R.map t + step p d = t

omit [Fintype T] in
theorem Tied.mem {x : T × Bool} (h : R.Tied x) : x.1 ∈ R.half := by
  obtain ⟨t,b⟩ := x
  cases b
  · rcases R.cover (R.map t) with h' | h'
    · exact (h.1 h').elim
    · rwa [R.involutive] at h'
  · exact h.1

def tie (x : (T × Bool) × Fin N) (η : T → Spin N) : ℝ :=
  if R.Tied x.1 then (η x.1.1).val x.2 else 0

omit [Fintype T] in
theorem continuous_tie (x : (T × Bool) × Fin N) : Continuous (R.tie x) := by
  unfold tie
  split_ifs
  · exact (EuclideanSpace.proj x.2).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply x.1.1))
  · exact continuous_const

omit [Fintype T] in
theorem dependsOn_tie (x : (T × Bool) × Fin N) : DependsOn (R.tie x) R.half := by
  intro η ζ h
  unfold tie
  split_ifs with hx
  · rw [h _ hx.mem]
  · rfl

theorem joint_eq (η : T → Spin N) : R.joint η = ∑ x, R.tie x η * R.tie x (η ∘ R.map) := by
  have hk (x : T × Bool) : ∑ k, R.tie (x,k) η * R.tie (x,k) (η ∘ R.map) =
      if R.Tied x then ⟪(η x.1).val,(η (R.map x.1)).val⟫_ℝ else 0 := by
    unfold tie
    split_ifs with hx
    · rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · simp only [zero_mul,Finset.sum_const_zero]
  rw [Fintype.sum_prod_type]
  simp only [hk]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  have h : ∑ t, (if R.Tied (t,false) then ⟪(η t).val,(η (R.map t)).val⟫_ℝ else 0) =
      ∑ t, if t ∉ R.half ∧ t + step p d = R.map t then
        ⟪(η t).val,(η (R.map t)).val⟫_ℝ else 0 := by
    rw [← R.equiv.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Tied,equiv_apply,R.involutive t,real_inner_comm (η t).val]
  rw [h,joint,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : t + step p d = R.map t <;> by_cases h2 : t ∈ R.half <;> simp [Tied,h1,h2]

/-- Reflection positivity of the periodic law. -/
theorem integral_nonneg {β : ℝ} (hβ : 0 ≤ β) {G : (T → Spin N) → ℝ} (hg : Continuous G)
    (hG : DependsOn G R.half) :
    0 ≤ ∫ η, G η * G (η ∘ R.map) ∂(torusLaw N β p).toMeasure := by
  rw [integral_torusLaw]
  refine div_nonneg ?_ (torusPartition_pos N β p).le
  let F (η : T → Spin N) := G η * Real.exp (β * R.part η)
  have hF : Continuous F := hg.mul (continuous_const.mul R.continuous_part).rexp
  have hd : DependsOn F R.half := fun η ζ h => by
    simp only [F,hG h,R.dependsOn_part h]
  have h := mirror_nonneg hβ R.involutive R.cover R.fixed (fun x => R.continuous_tie (N := N) x)
    (fun x => R.dependsOn_tie x) hF hd
  refine h.trans_eq (integral_congr_ae (.of_forall fun η => ?_))
  simp only [F,torusWeight,R.energy_eq η,R.joint_eq η,mul_add,Real.exp_add]
  ring

end Mirror

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
