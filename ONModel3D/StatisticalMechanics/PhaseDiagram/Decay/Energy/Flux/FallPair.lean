module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Definition
public import MaximalCorrelation.Curvature
public import MaximalCorrelation.Shift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The reflected pairing of transverse translates of even local observables,
non-gaussianity/reconnect/prefix.md (7). For observables even in the first
coordinate the mirror in a normal plane acts as a normal translation, so the
pairing is a translation form of the covariance on a slice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (Configuration IsLocalL2 IsReflectionPositiveState Normal
  mem_shift cov_shift shift_shift shift_zero)
open Radial (slice)
open Ratio (turn)

local notation "τ" => QFTInfra.LatticeMaximalCorrelation.shift

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {ι : Type*} [Fintype ι] {F G : ι → Configuration S → ℝ} {f g : Configuration S → ℝ} {r n : ℕ}

/-- The summed covariance of two families against a common translation. -/
def cross (μ : Measure (Configuration S)) (F G : ι → Configuration S → ℝ) (x : Site) : ℝ :=
  ∑ c, covariance (F c) (τ x (G c)) μ

omit [MeasurableSpace S] in
/-- The mirror of a transverse translate of an even observable is a translate. -/
theorem mirror_shift (hg : ∀ σ, g (σ ∘ turn) = g σ) (d : ℕ) (z : ℤ × ℤ) :
    (fun ω : Configuration S => τ (slice 0 z) g (ω ∘ (Normal.axis 0).mirror (-(d:ℤ)))) =
      τ (-slice d (-z)) g := by
  funext ω
  change g _ = g _
  rw [← hg (QFTInfra.LatticeMaximalCorrelation.translate (-slice d (-z)) ω)]
  refine congrArg g (funext fun x => congrArg ω (funext fun k => ?_))
  fin_cases k <;> simp [Normal.mirror,turn,slice,-Matrix.cons_add]
  omega

theorem slice_sub (d : ℕ) (y z : ℤ × ℤ) : slice d (-z) + slice 0 y = slice d (y - z) := by
  funext k
  fin_cases k <;> simp [slice] <;> omega

theorem pair_slice (hμ : IsReflectionPositiveState μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (he : ∀ σ, g (σ ∘ turn) = g σ) (d j : ℕ) (y z : ℤ × ℤ) :
    (Normal.axis 0).pair μ (-(d:ℤ)) (τ (slice 0 y) f) (τ (slice 0 z) g) j =
      covariance g (τ (slice (d+j) (y - z)) f) μ := by
  rw [Normal.pair,show -(d:ℤ) - j = -((d+j : ℕ):ℤ) by push_cast; ring,mirror_shift he,
    ← cov_shift hμ (slice (d+j) (-z)) (mem_shift hμ _ hf) (mem_shift hμ _ hg),shift_shift,
    shift_shift,add_neg_cancel,shift_zero,slice_sub,covariance_comm]

/-- Exchanging the two families reverses the transverse coordinates. -/
theorem cross_swap (hμ : IsReflectionPositiveState μ) (hF : ∀ c, MemLp (F c) 2 μ)
    (hG : ∀ c, MemLp (G c) 2 μ) (eF : ∀ c σ, F c (σ ∘ turn) = F c σ)
    (eG : ∀ c σ, G c (σ ∘ turn) = G c σ) (n : ℕ) (y : ℤ × ℤ) :
    cross μ G F (slice n y) = cross μ F G (slice n (-y)) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  have h₁ := pair_slice hμ (hF c) (hG c) (eG c) n 0 y 0
  have h₂ := pair_slice hμ (hG c) (hF c) (eF c) n 0 0 y
  rw [add_zero,sub_zero] at h₁
  rw [add_zero,zero_sub] at h₂
  rw [← h₁,← h₂,Normal.pair_comm _ hμ _ (mem_shift hμ _ (hF c)) (mem_shift hμ _ (hG c))]

variable [IsProbabilityMeasure μ]

/-- The pairing of a sum of transverse translates. -/
theorem pair_sum (hμ : IsReflectionPositiveState μ) (hf : MemLp f 2 μ)
    (he : ∀ σ, f (σ ∘ turn) = f σ) (d j : ℕ) (T : Finset (ℤ × ℤ)) :
    (Normal.axis 0).pair μ (-(d:ℤ)) (∑ y ∈ T, τ (slice 0 y) f)
        (∑ y ∈ T, τ (slice 0 y) f) j =
      ∑ y ∈ T, ∑ z ∈ T, covariance f (τ (slice (d+j) (y - z)) f) μ := by
  have hm (y : ℤ × ℤ) := mem_shift hμ (slice 0 y) hf
  have hp := (Normal.axis 0).mirror_preserving hμ (-(d:ℤ) - j)
  have hs : (fun ω : Configuration S => (∑ y ∈ T, τ (slice 0 y) f)
      (ω ∘ (Normal.axis 0).mirror (-(d:ℤ) - j))) =
      ∑ y ∈ T, fun ω => τ (slice 0 y) f (ω ∘ (Normal.axis 0).mirror (-(d:ℤ) - j)) := by
    funext ω
    simp only [Finset.sum_apply]
  have hn (y : ℤ × ℤ) : MemLp (fun ω => τ (slice 0 y) f
      (ω ∘ (Normal.axis 0).mirror (-(d:ℤ) - j))) 2 μ := (hm y).comp_measurePreserving hp
  rw [Normal.pair,hs,covariance_sum_left' (fun y _ => hm y) (memLp_finsetSum' _ fun y _ => hn y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [covariance_sum_right' (fun z _ => hn z) (hm y)]
  exact Finset.sum_congr rfl fun z _ => pair_slice hμ hf hf he d j y z

/-- Both the first drop and the drop of the drop are translation forms of a positive kernel. -/
theorem form_fall (hμ : IsReflectionPositiveState μ)
    (hF : ∀ c, IsLocalL2 μ (box r : Set Site) (F c)) (eF : ∀ c σ, F c (σ ∘ turn) = F c σ)
    (hn : 2*r ≤ n) (T : Finset (ℤ × ℤ)) :
    0 ≤ ∑ y ∈ T, ∑ z ∈ T, (cross μ F F (slice n (y - z)) - cross μ F F (slice (n+1) (y - z))) ∧
    0 ≤ ∑ y ∈ T, ∑ z ∈ T,
      ((cross μ F F (slice n (y - z)) - cross μ F F (slice (n+1) (y - z))) -
        (cross μ F F (slice (n+1) (y - z)) - cross μ F F (slice (n+2) (y - z)))) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let A : Set Site := ⋃ y ∈ T, (slice 0 y + ·) '' (box r : Set Site)
  have hA : A.Finite := T.finite_toSet.biUnion fun y _ => (box r).finite_toSet.image _
  have hs : A ⊆ {x | -((2*r : ℕ):ℤ) ≤ (Normal.axis 0).ht x} := by
    intro x hx
    simp only [A,Set.mem_iUnion,Set.mem_image] at hx
    obtain ⟨y,_,u,hu,rfl⟩ := hx
    have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hu) 0)
    simp only [Set.mem_ofPred_eq,Normal.axis_ht,Pi.add_apply,slice,Matrix.cons_val_zero]
    push_cast
    omega
  have hl (c : ι) : IsLocalL2 μ A (∑ y ∈ T, τ (slice 0 y) (F c)) :=
    IsLocalL2.sum fun y hy => ((hF c).shift_image hμ (slice 0 y)).mono
      (Set.subset_biUnion_of_mem (u := fun y => (slice 0 y + ·) '' (box r : Set Site)) hy)
  have hp (i : ℕ) : ∑ y ∈ T, ∑ z ∈ T, cross μ F F (slice (2*r+i) (y - z)) =
      ∑ c, (Normal.axis 0).pair μ (-((2*r : ℕ):ℤ)) (∑ y ∈ T, τ (slice 0 y) (F c))
        (∑ y ∈ T, τ (slice 0 y) (F c)) i := by
    simp only [fun c => pair_sum hμ (hF c).memLp (eF c) (2*r) i T,cross]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  have h₁ := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) =>
    sub_nonneg.mpr ((Normal.axis 0).pair_antitone hμ hA hs (hl c) (Nat.le_succ j))
  have h₂ := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) =>
    sub_nonneg.mpr ((Normal.axis 0).pair_convex hμ hA hs (hl c) j)
  simp only [Finset.sum_sub_distrib,Nat.succ_eq_add_one,← hp] at h₁ h₂
  simp only [Finset.sum_sub_distrib,add_assoc]
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
