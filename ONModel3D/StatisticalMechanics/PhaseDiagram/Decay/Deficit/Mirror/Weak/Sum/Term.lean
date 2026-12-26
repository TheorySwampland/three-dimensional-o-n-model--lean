module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Point.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Factor

/-! Multiply the gains before summing the positions of each part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory
open Price renaming coarse → cutTo
open Cumulant.Count (kernel)
open Table.Partition (Within)
open Box (ends shifted)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {C Y ε b : ℝ} {W R g l k K : ℕ}

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D A H : Finset ι} {x : ι → Site}
  {π : Finpartition D} {p : ℤ} {a : ℕ}

def Spread (R W : ℕ) (x : ι → Site) (π : Finpartition D) (a : ℕ) : Prop :=
  ∃ d : Finset ι → ℕ, a ≤ ∑ P ∈ π.parts, d P ∧ ∀ P ∈ π.parts,
    Marks (fun i : ↥P => x i) (W * top (R/W)) (W * step (R/W)) (d P)

theorem Marked.term (h : Marked i j ν l W R g Y) (hs : Size l (R/W))
    (hI : Block.Input i j ν (l^4) W g C Y) (hd : #D ≤ l) (ha : Block.Allowed π A H)
    (hx : Block.Gap D A p g x) (hp : Spread R W x π a) :
    |Block.term i j ν π x| * bonus (R/W)^a ≤
      ∏ P ∈ π.parts, Bundle.price i j ν (l^4) W Y A H x P := by
  obtain ⟨d,h₁,h₂⟩ := hp
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bonus_one hs.ratio.le) h₁)
    (abs_nonneg _)).trans ?_
  rw [Block.term,abs_prod,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  have hb := zero_le_one.trans (bonus_one hs.ratio.le)
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hb _)) fun P hP => ?_
  have hd' : Fintype.card ↥P ≤ l := by
    rw [Fintype.card_coe]; exact (card_le_card (π.subset hP)).trans hd
  have hh : 2 ≤ Fintype.card ↥P := by rw [Fintype.card_coe]; exact (ha P hP).1
  have he := hx.plane (π.subset hP)
  have hl : l ≤ l^4 := le_self_pow₀ (by have := hs.base; omega) (by decide)
  have hm := ha.coarse hP
  rcases Nat.eq_zero_or_pos (d P) with h₀|h₀
  · rw [h₀,pow_zero,mul_one]
    have ht := hI.point p ↥P hh (hd'.trans hl) (fun a => x a) (cutTo A P) (cutTo H P) he hm
    rw [← Block.coarse_compl] at ht
    exact ht
  have ht := (h hh hd' he h₀ (h₂ P hP)).trans
    (Price.factor_both (i := i) (j := j) (ν := ν) hI.y (cutTo H P) (cutTo A P) (fun a => x a))
  rw [← Block.coarse_compl] at ht
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
