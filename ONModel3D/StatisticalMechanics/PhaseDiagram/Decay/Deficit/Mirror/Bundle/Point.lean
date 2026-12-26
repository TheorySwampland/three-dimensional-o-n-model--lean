module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Factor

/-! Extracting the fixed blocks from the signed sum and recombining their two side factors with those of the united part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle

open Finset

open Finish (Pieces active mem_active subset_active)
open Price renaming coarse → cutTo

variable {ι : Type} [DecidableEq ι] {D A C H U P : Finset ι} {π : Finpartition D}

open MeasureTheory
open Cumulant.Count (kernel)
open Block (side sidePrice term)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n W g : ℕ} {B Y : ℝ} {p : ℤ} [Fintype ι]

variable {𝒰 : Type} [Fintype 𝒰] {x : 𝒰 → ι → Site} {o : 𝒰} {w : 𝒰 → ℝ} {X : ℝ}

def moving (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (π : Finpartition D)
    (H : Finset ι) (x : 𝒰 → ι → Site) (w : 𝒰 → ℝ) : ℝ :=
  ∑ u, w u * ∏ P ∈ touched π H, kernel i j ν (fun t : ↥P => x u t)

def signed (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (π : Finpartition D)
    (x : 𝒰 → ι → Site) (w : 𝒰 → ℝ) : ℝ :=
  ∑ u, w u * term i j ν π (x u)

omit [Fintype ι] [Fintype 𝒰] in
theorem fixed_eq (hf : ∀ u, ∀ k ∈ D, k ∉ H → x u k = x o k) (P : Finset ι)
    (hP : P ∈ fixed π H) (u : 𝒰) :
    kernel i j ν (fun t : ↥P => x u t) = kernel i j ν (fun t : ↥P => x o t) := by
  obtain ⟨hP,he⟩ := mem_filter.1 hP
  exact congrArg (kernel i j ν) (funext fun t => hf u _ (π.subset hP t.2) (disjoint_left.1 he t.2))

omit [Fintype ι] in
theorem separate (hf : ∀ u, ∀ k ∈ D, k ∉ H → x u k = x o k) :
    signed i j ν π x w = moving i j ν π H x w *
      ∏ P ∈ fixed π H, kernel i j ν (fun t : ↥P => x o t) := by
  rw [signed,moving,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [term, parts_eq π H, prod_union (distinct π H),
    prod_congr rfl (fun P hP => fixed_eq (i := i) (j := j) (ν := ν) hf P hP u)]
  ring

theorem combine (h : Block.Input i j ν n W g B Y) (hd : #D ≤ n)
    (ha : Block.Allowed π A C) (he : (core π H).Nonempty)
    (hf : ∀ u, ∀ k ∈ D, k ∉ H → x u k = x o k)
    (hg : Block.Gap (D \ H) A p g (x o))
    (hm : |moving i j ν π H x w| ≤ X * price i j ν n W Y A C (x o) (core π H)) :
    |signed i j ν π x w| ≤ X * ∏ P ∈ (join he).parts, price i j ν n W Y A C (x o) P := by
  rw [separate hf, abs_mul, abs_prod, join_parts, prod_insert (fresh he), ← mul_assoc]
  refine mul_le_mul hm (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun P hP => ?_)
    (prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans hm)
  obtain ⟨hP',hh⟩ := mem_filter.1 hP
  exact one h hd ha hP' (p := p) fun k hk =>
    hg k (mem_sdiff.2 ⟨π.subset hP' hk,disjoint_left.1 hh hk⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle
end
