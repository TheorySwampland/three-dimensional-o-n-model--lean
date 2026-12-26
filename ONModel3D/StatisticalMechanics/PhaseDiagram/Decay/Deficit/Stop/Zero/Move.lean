module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Input

/-! Translation of a marked configuration into the cube of the record.
The old height at its marked slot accounts for all multiplicities,
positive/pinch.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open Finset MeasureTheory Ladder
open Cumulant.Count (level Narrow)
open Terminal (baseJet)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r k : ℕ} {ρ C u : ℝ}

/-- A common translation preserves the dyadic diameter. -/
theorem level_slide (R : ℕ) (t : ℤ) (x : Fin r → Site) :
    level R (fun a => slide t (x a)) = level R x := by
  classical
  have he (L : ℝ) : Narrow L (fun a => slide t (x a)) ↔ Narrow L x := by
    simp only [Narrow, Mirror.slide_eq, Pi.add_apply, Int.cast_add, add_sub_add_right_eq_sub]
  unfold level
  exact le_antisymm (Nat.findGreatest_mono_left (fun _ => (he _).mp) _)
    (Nat.findGreatest_mono_left (fun _ => (he _).mpr) _)

/-- A dyadic mark admits a common set of at most `4 I.size R` integer heights. -/
theorem heights (hR : 1 ≤ R) (s w : ℝ) (I : Joint.Mark R) :
    ∃ F : Finset ℤ, (#F:ℝ) ≤ 4 * I.size * R ∧
      ∀ x : ↥(slab s w R), Lift.test (I.label s w) x → x.val 0 ∈ F := by
  obtain ⟨t,u,hu,_,hu',hI⟩ := Joint.Mark.within hR s w I
  refine ⟨Terminal.levels t u R,(Terminal.card_levels ((by positivity : (0:ℝ) ≤ 1/R).trans hu)).trans
    (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg _)),fun x hx => ?_⟩
  have he : x ∈ band (slab s w R) t u R := by
    cases I with
    | none =>
      obtain ⟨rfl,rfl⟩ := hI
      have h := mem_slab.mp x.property
      exact ⟨h.2.1,by rw [Int.cast_zero,zero_add,one_mul]; exact_mod_cast (h.1 0).2⟩
    | some I => exact hI hx
  exact Terminal.level_mem he.1 he.2

/-- The marked square sum gains the full relative width, uniformly even when the
initial slab reaches the far face. The translations use the back half of the cube. -/
theorem Box.marked (h : Box i j ν R ρ C) (hν : IsReflectionPositiveState ν.toMeasure)
    (hR : 1 ≤ R) (h₂ : 2 ≤ r) (h₃ : r ≤ 3) (hk : k ≤ Nat.log 2 R) (a : Fin r)
    {X : Finset (Fin r → Site)} {F : Finset ℤ} (hF : (#F:ℝ) ≤ u * R)
    (hx : ∀ x ∈ X, ∀ l, 0 < x l 0 ∧ ∀ c, -(R:ℤ) ≤ x l c ∧ x l c ≤ R)
    (hlev : ∀ x ∈ X, level R x = k) (hi : ∀ x ∈ X, x a 0 ∈ F) :
    ∑ x ∈ X, baseJet i j ν R x ^ 2 ≤ u * (C * ((2:ℝ)^k)^power ρ r)^2 := by
  classical
  let φ (d : ℕ) (x : Fin r → Site) := fun l => slide (-d) (x l)
  let Y := (range R).biUnion fun d => X.image (φ d)
  have hy (y) (hy : y ∈ Y) : ∃ d < R, ∃ x ∈ X, φ d x = y := by
    obtain ⟨d,hd,h'⟩ := mem_biUnion.mp hy
    exact ⟨d,mem_range.mp hd,mem_image.mp h'⟩
  have hb : ∑ y ∈ Y, baseJet i j ν R y ^ 2 ≤ (C * ((2:ℝ)^k)^power ρ r)^2 := by
    refine h r h₂ h₃ k hk Y (fun y hy' l c => ?_) (fun y hy' => ?_)
    · obtain ⟨d,hd,x,hx',rfl⟩ := hy y hy'
      obtain ⟨h₀,hb⟩ := hx x hx' l
      have h₁ : |φ d x l c| ≤ (R:ℤ) := by
        have hc := hb 0
        fin_cases c
        · change |x l 0 + -(d:ℤ)| ≤ _
          rw [abs_le]
          omega
        · exact abs_le.mpr (hb 1)
        · exact abs_le.mpr (hb 2)
      exact_mod_cast h₁
    · obtain ⟨d,_,x,hx',rfl⟩ := hy y hy'
      exact (level_slide R (-d) x).trans (hlev x hx')
  have ha := Terminal.sum_back (g := R) (Y := Y) (f := fun x => baseJet i j ν R x ^ 2)
    a (fun _ => sq_nonneg _) hi (fun x hx' d hd =>
      mem_biUnion.mpr ⟨d,mem_range.mpr hd,mem_image_of_mem (φ d) hx'⟩) fun x _ d _ =>
        le_of_eq (congrArg (· ^ 2) (Terminal.joint_shift (i := i) (j := j) (R := R)
          hν (-d) x univ).symm)
  have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
  refine le_of_mul_le_mul_left (ha.trans ?_) hR₀
  exact ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hF (sq_nonneg _))).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
