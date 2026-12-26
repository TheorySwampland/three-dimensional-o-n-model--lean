module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Move
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Submatrix

/-! A signed dyadic part as a matrix, with one slot on the left. The choice of
column index covers both the second and third cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open Finset MeasureTheory Ladder
open Cumulant.Count (level glue glue_self glue_other lowPart low_full)
open Terminal (baseJet)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r k : ℕ} {ρ C s w : ℝ} {W : Type}

abbrev SiteIn (s w : ℝ) (R : ℕ) := ↥(slab s w R)

/-- The tuple of sites represented by a matrix entry. -/
def tuple (a : Fin r) (g : W → {l // l ≠ a} → SiteIn s w R)
    (p : SiteIn s w R × W) (l : Fin r) : Site :=
  (glue a p.1 (g p.2) l).val

/-- One diameter scale of the signed matrix. -/
def part (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (a : Fin r)
    (g : W → {l // l ≠ a} → SiteIn s w R) (k : ℕ) : Matrix (SiteIn s w R) W ℝ :=
  Matrix.of fun x y => if level R (tuple a g (x,y)) = k then baseJet i j ν R (tuple a g (x,y)) else 0

variable {a : Fin r} {g : W → {l // l ≠ a} → SiteIn s w R}

theorem tuple_injective (hg : Function.Injective g) : Function.Injective (tuple a g) := by
  intro p p' h
  have he (l) : glue a p.1 (g p.2) l = glue a p'.1 (g p'.2) l := Subtype.ext (congrFun h l)
  refine Prod.ext ?_ (hg (funext fun l => ?_))
  · simpa only [glue_self] using he a
  · simpa only [glue_other] using he l

theorem sum_part (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) (a : Fin r)
    (g : W → {l // l ≠ a} → SiteIn s w R) :
    (∑ k ∈ range (Nat.log 2 R + 1), part i j ν R a g k) =
      Matrix.of fun x y => zero i j ν R (slab s w R) (glue a x (g y)) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [part, Matrix.of_apply]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (Cumulant.Count.level_le R _)))]
  rfl

variable [Fintype W] [DecidableEq W]

/-- The marked part gains half a power of the width in Hilbert–Schmidt norm. -/
theorem Box.part_two (h : Box i j ν R ρ C) (hν : IsReflectionPositiveState ν.toMeasure)
    (hC : 0 ≤ C) (hR : 1 ≤ R) (h₂ : 2 ≤ r) (h₃ : r ≤ 3) (hk : k ≤ Nat.log 2 R)
    (hg : Function.Injective g) (b : Fin r) (I : Joint.Mark R) (P : SiteIn s w R → W → Prop)
    (hp : ∀ x y, P x y → Lift.test (I.label s w) (glue a x (g y) b)) :
    Schatten.norm 2 (Ladder.Low.keep P (part i j ν R a g k)) ≤
      2*C * I.size^(1/2:ℝ) * ((2:ℝ)^k)^power ρ r := by
  classical
  let U := (univ : Finset (SiteIn s w R × W)).filter fun p => P p.1 p.2 ∧ level R (tuple a g p) = k
  have h₁ : Schatten.norm 2 (Ladder.Low.keep P (part i j ν R a g k)) ^ 2 =
      ∑ z ∈ U.image (tuple a g), baseJet i j ν R z ^ 2 := by
    rw [Schatten.norm_two_sq, sum_image (tuple_injective hg).injOn]
    unfold U
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [Ladder.Low.keep,part,Matrix.of_apply]
    by_cases h₁ : P x y <;> by_cases h₂ : level R (tuple a g (x,y)) = k <;> simp [h₁,h₂]
  obtain ⟨F,hF,hf⟩ := heights hR s w I
  have hu := I.size_pos
  refine (sq_le_sq₀ (Schatten.norm_nonneg _ _) (by positivity)).mp ?_
  rw [h₁]
  refine (h.marked hν hR h₂ h₃ hk b hF (fun z hz l => ?_) (fun z hz => ?_)
    (fun z hz => ?_)).trans_eq ?_
  · obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    have hx := mem_slab.mp (glue a p.1 (g p.2) l).property
    exact ⟨hx.2.1,hx.1⟩
  · obtain ⟨p,hp',rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp').2.2
  · obtain ⟨p,hp',rfl⟩ := mem_image.mp hz
    exact hf _ (hp p.1 p.2 (mem_filter.mp hp').2.1)
  · rw [← Real.sqrt_eq_rpow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu.le]
    ring

/-- A signed restriction of one dyadic part is dominated by the positive full-width part. -/
theorem part_four_le (hs : s ≤ 1) (hw : w ≤ 1) (hg : Function.Injective g)
    (M : Matrix (SiteIn s w R) W ℝ) (hle : ∀ x y, |M x y| ≤ |part i j ν R a g k x y|) :
    Schatten.norm 4 M ≤ Schatten.norm 4 (lowPart i j ν R w a a 0 1 k) := by
  classical
  let f (x : SiteIn s w R) : SiteIn 1 w R := ⟨x.val,slab_mono hs le_rfl x.property⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : SiteIn 1 w R => z.val) h)
  let g' (y : W) (l : {l // l ≠ a}) := f (g y l)
  have hg' : Function.Injective g' := fun _ _ h => hg (funext fun l => hf (congrFun h l))
  refine (Schatten.norm_four_le_of_abs ?_).trans (Schatten.norm_part_le (by norm_num) _ hf hg')
  intro x y
  refine (hle x y).trans ?_
  have h₁ : glue a (f x) (g' y) = fun l => f (glue a x (g y) l) := by
    funext l
    by_cases hl : l = a <;> simp [glue,g',hl]
  simp only [part, Matrix.of_apply, Matrix.submatrix_apply, lowPart, low_full hw]
  change |if level R (tuple a g (x,y)) = k then _ else _| ≤
    if level R (fun l => (glue a (f x) (g' y) l).val) = k then
      |zero i j ν R (slab 1 w R) (glue a (f x) (g' y))| else 0
  rw [h₁]
  change |if level R (tuple a g (x,y)) = k then _ else _| ≤
    if level R (tuple a g (x,y)) = k then |baseJet i j ν R (tuple a g (x,y))| else 0
  split <;> simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
