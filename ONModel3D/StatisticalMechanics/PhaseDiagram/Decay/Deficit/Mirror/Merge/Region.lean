module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Level

/-! The displacement of the auxiliary positions is constant on each group. Positions in
different groups are separated at the physical scale of the test and at every auxiliary
projection. Thus the sequence of close pairs is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Near)
open Cumulant.Model (Param)

variable [Fintype ι] {P : Param} {L : ι → List (Finset ι)} {y : ι → Site}
  {M R : ℝ} {l : ℕ}

/-- Conditions on the physical positions, independent of the smoothing order. -/
structure Region (M R : ℝ) (x : ι → Site) (L : ι → List (Finset ι)) : Prop where
  count : ∀ i, (L i).length ≤ 3
  center : ∀ i, ∀ U ∈ L i, i ∈ U
  gap : ∀ i, ∀ U ∈ L i, Strip x univ U 0 ⌊R / M⌋₊

/-- A comparison of the physical and auxiliary positions. -/
structure Offset (R : ℝ) (x y : ι → Site) (L : ι → List (Finset ι)) : Prop where
  same : ∀ i j, shares L i j → x i - x j = y i - y j
  far : ∀ i j, ¬ shares L i j → ∀ n : Normal, IsFace n →
    R ≤ |((n.ht (y i) - n.ht (y j) : ℤ) : ℝ)|

theorem Region.groups (h : Region P.M P.L x L) (hp : P.Fits) (he : P.ε ≤ 1/4)
    (hj : Levels P.M P.L P.J) : Groups P x L :=
  ⟨h.count,h.center,fun _ hl hJ i U hu => (h.gap i U hu).reduce
    (Nat.le_floor (hj.room_le hp he (mem_Icc.2 ⟨hl,hJ⟩)))⟩

omit [DecidableEq ι] [Fintype ι] in
theorem near_ball {y z : Site} {l : ℕ} (h : Near ((P.M:ℝ)^l) y z) :
    y ∈ ball z (P.M^l) := fun c => by exact_mod_cast h c

theorem Groups.near_shares (h : Groups P x L) (hl : 1 ≤ l) (hj : l ≤ P.J)
    {i j : ι} (hx : Near ((P.M:ℝ)^l) (x i) (x j)) : shares L i j := by
  intro U hu
  by_contra ht
  obtain ⟨_,n,_,a,b,_,hin,hout⟩ := h.gap l hl hj i U hu
  have h₁ := hin i (h.center i U hu)
  have h₂ := hout j (mem_sdiff.2 ⟨mem_univ _,ht⟩)
  have h₃ := ht_ball n (near_ball (P := P) hx)
  unfold room margin at h₂
  omega

omit [DecidableEq ι] [Fintype ι] in
theorem Offset.near_shares (h : Offset P.L x y L) (hp : P.Fits) (hj : Levels P.M P.L P.J)
    (hl : l ∈ Icc 1 P.J) {i j : ι} (hy : Near ((P.M:ℝ)^l) (y i) (y j)) : shares L i j := by
  by_contra he
  have h₁ := h.far i j he (.axis 0) (.inl ⟨0,rfl⟩)
  have h₂ := ht_ball (.axis 0) (near_ball (P := P) hy)
  have h₃ : |(Normal.axis 0).ht (y i) - (Normal.axis 0).ht (y j)| ≤ 2 * (P.M^l : ℕ) := by
    rw [abs_le]
    omega
  have h₄ : P.L ≤ 2 * (P.M:ℝ)^l := h₁.trans (by exact_mod_cast h₃)
  have h₅ := hj.room l hl
  have h₆ : 2 < (P.M:ℝ)^60 := lt_of_lt_of_le (by linarith [base_ge hp] : (2:ℝ) < P.M)
    (le_self_pow₀ (base_one hp) (by decide))
  have hm := hp.M_pos
  exact (not_lt.2 (h₅.trans h₄)) (mul_lt_mul_of_pos_right h₆ (by positivity))

theorem Region.align (h : Region P.M P.L x L) (ho : Offset P.L x y L)
    (hp : P.Fits) (he : P.ε ≤ 1/4) (hj : Levels P.M P.L P.J) : Aligned P x y L := by
  refine ⟨fun l hl hj' i j => ?_,ho.same,fun l hl hj' i j hs n hn => ?_⟩
  · have eq (hs : shares L i j) (c : Fin 3) : x i c - x j c = y i c - y j c :=
      congrFun (ho.same i j hs) c
    exact ⟨fun hx c => by rw [← eq ((h.groups hp he hj).near_shares hl hj' hx)]; exact hx c,
      fun hy c => by rw [eq (ho.near_shares hp hj (mem_Icc.2 ⟨hl,hj'⟩) hy)]; exact hy c⟩
  · have h₁ : 1 ≤ P.L / P.M^l :=
      (one_le_div (by have := hp.M_pos; positivity)).2 (hj.low_at hj')
    refine le_trans ?_ (ho.far i j hs n hn)
    unfold Param.gap Param.ratio
    rw [max_eq_right h₁]
    exact hj.upper (mem_Icc.2 ⟨hl,hj'⟩) (by norm_num) (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
