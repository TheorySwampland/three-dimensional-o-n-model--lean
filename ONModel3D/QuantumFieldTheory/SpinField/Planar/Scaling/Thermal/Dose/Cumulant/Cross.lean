module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Expand

/-! The diameter factor of a crossing cumulant. The cutoff K only
enters through the separation constant. The comparison is paid once
per crossing block and does not depend on the total order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (Within)

variable {I : Type} [Fintype I] [DecidableEq I] {M R K n : ℕ}
  {B η a d u C : ℝ} {g : I → I} {x : I → LatticeBond} {A : Finset I} {r : I → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}

theorem mark_mono (hR : 0 < R) (ha : 0 ≤ a) (hd : 0 < d) (hu : d ≤ u) :
    mark R a u ≤ mark R a d := by
  have hp : 0 < (R : ℝ) := by positivity
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) ha
  exact Real.log_le_log (div_pos hp (hd.trans_le hu))
    (div_le_div_of_nonneg_left hp.le hd hu)

theorem mark_transfer (hR : 0 < R) (ha : 0 ≤ a) (hη : 0 < η)
    (hd : 0 < d) (hu : η * d ≤ u) :
    mark R a u ≤ mark 1 a η * mark R a d := by
  have hp : 0 < (R : ℝ) := by positivity
  refine (mark_mono hR ha (mul_pos hη hd) hu).trans ?_
  unfold mark
  rw [← Real.exp_add,← mul_add,Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left (max_le (add_nonneg (height_nonneg ..)
    (height_nonneg ..)) ?_) ha
  rw [Nat.cast_one,show (R : ℝ) / (η*d) = (1/η) * (R/d) by ring,
    Real.log_mul (by positivity) (by positivity)]
  exact add_le_add (le_max_right ..) (le_max_right ..)

theorem Separated.far (hs : Separated K B η x r g)
    (hc : ¬ Within g A) {i : I} :
    ∃ j ∈ A, η * r i ≤ gap (x i) (x j) := by
  have h : ∃ j ∈ A, g i ≠ g j := by
    by_contra! hf
    exact hc fun a ha b hb => (hf a ha).symm.trans (hf b hb)
  obtain ⟨j,hj,hne⟩ := h
  exact ⟨j,hj,le_of_not_ge fun h => hs.2 i j hne (.inl h)⟩

/-- The first, finite-order estimate of (3). Its diameter factor is
written against every pair, equivalently against a farthest pair. -/
def Low (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (a C : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (x : I → LatticeBond) (A : Finset I),
    A.Nonempty → A.card ≤ K → ∃ t : Tree I, t.Fits A ∧
      ∀ i ∈ A, ∀ j ∈ A, |block ν T M R x A| ≤
        C^A.card * t.product R a x A * mark R a (gap (x i) (x j))

theorem Low.crossing (h : Low ν T M R K a C)
    (hR : 0 < R) (ha : 0 ≤ a) (hC : 0 ≤ C) (hη : 0 < η) (hr : Near R K x r)
    (hs : Separated K B η x r g) (hc : ¬Within g A) (hK : A.card ≤ K) :
    ∃ t : Tree I, t.Fits A ∧
      |-block ν T M R x A| ≤ (C * mark 1 a η)^A.card * branch R a x r t A := by
  have hn : A.Nonempty := by
    by_contra! hh
    subst A
    exact hc fun i hi => (notMem_empty i hi).elim
  obtain ⟨t,ht,hb⟩ := h x A hn hK
  obtain ⟨j,hj,hd⟩ := hs.far (i := t.root) hc
  have hm := mark_transfer hR ha hη (hr.1 t.root).1 hd
  have hle : 1 ≤ mark 1 a η := Real.one_le_exp_iff.mpr
    (mul_nonneg ha (height_nonneg ..))
  refine ⟨t,ht,?_⟩
  rw [abs_neg,branch,mul_pow]
  have hp : 0 ≤ t.product R a x A := (Real.exp_pos _).le
  have hp' : 0 ≤ mark R a (r t.root) := (Real.exp_pos _).le
  have h1 := le_self_pow₀ hle (card_pos.mpr hn).ne'
  calc
    _ ≤ _ := hb _ ht.1 _ hj
    _ ≤ C^A.card * t.product R a x A * ((mark 1 a η)^A.card * mark R a (r t.root)) :=
      mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right h1 hp')) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
