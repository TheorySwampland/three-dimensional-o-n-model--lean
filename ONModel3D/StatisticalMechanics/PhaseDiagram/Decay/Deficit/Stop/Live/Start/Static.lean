module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Start.Error
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Second

/-! Zero-field input for the phase estimates: sums of fourth powers of
the pair and both marked orientations of the triple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ}

/-- The unmarked block is the sole cell at level zero. -/
theorem mark_cell (s w : ℝ) (I : Mark R) :
    ∃ (k : ℕ) (t : Fin (2^k)), 2^k ≤ R+1 ∧ I.size = ((1:ℝ)/2)^k ∧
      Lift.test (I.label s w) = fun x => Cut.faceCell Cut.slabHeight k x = t := by
  cases I with
  | some I => exact ⟨I.1.val,I.2,I.cell_count,rfl,rfl⟩
  | none =>
    refine ⟨0,0,by simp,by simp [Mark.size],funext fun x => propext ⟨fun _ => ?_,fun _ => trivial⟩⟩
    exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Cut.faceCell Cut.slabHeight 0 x).isLt))

/-- Static bounds after fixing the initial values. -/
structure Static (F : Low.Flow ↥(slab s w R) K) (b : ℝ) : Prop where
  two : ∀ k : ℕ, 2^k ≤ R+1 → Low.quad (fun t : Fin (2^k) => norm 4
    (Low.keep (fun _ y => Cut.faceCell Cut.slabHeight k y = t) (Matrix.of (F.two 0)))) ≤
      b * ((2:ℝ)^k)^(-(1/32):ℝ)
  three : ∀ I : Mark R, Low.startThree F (Lift.test (I.label s w)) ≤ b * I.size^(9/20:ℝ)

theorem mark_transpose {V : Type} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {p : ℝ} (hp : 1 < p) (hs : ∀ x y, M x y = M y x) (I : V → Prop) :
    norm p (Low.keep (fun _ y => I y) M) = norm p (Low.keep (fun x _ => I x) M) := by
  rw [← Schatten.norm_transpose hp.le]
  refine congrArg (norm p) (Matrix.ext fun x y => ?_)
  simp only [Matrix.transpose_apply,Low.keep,Matrix.of_apply,hs y x]

theorem static_rebase {C b : ℝ} (hp : Zero.Pinched i j ν R C)
    (hs : s ≤ 1) (hw : 1/R ≤ w) (hw' : w ≤ 1) (hb : C * w^(1/1000:ℝ) ≤ b)
    (F : Low.Flow ↥(slab s w R) K) :
    Static (F.rebase (pair i j ν R s w) (triple i j ν R s w)) b := by
  obtain ⟨h₃,h₂⟩ := hp s w hs hw hw'
  constructor
  · intro k hk
    simp only [Low.Flow.rebase_two_zero]
    refine le_trans (le_of_eq ?_) ((h₂ k hk).trans (mul_le_mul_of_nonneg_right hb (by positivity)))
    refine congrArg Low.quad (funext fun t => ?_)
    exact mark_transpose (by norm_num : (1:ℝ) < 4)
      (M := Zero.two i j ν R s w) (fun x y => pair_symm x y)
      (fun x => Cut.faceCell Cut.slabHeight k x = t)
  · intro I
    simp only [Low.startThree,Low.initThree,Low.Flow.rebase_three_zero]
    exact (h₃ I).trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg I.size_pos.le _))

namespace Static

variable {F : Low.Flow ↥(slab s w R) K} {b : ℝ}

theorem pair_le (h : Static F b) (I : Mark R) :
    norm 4 (Low.keep (fun _ y => Lift.test (I.label s w) y) (Matrix.of (F.two 0))) ≤
      b * I.size^(1/32:ℝ) := by
  obtain ⟨k,t,hk,h₁,h₂⟩ := mark_cell s w I
  rw [h₁,h₂,← Lift.price_dyadic]
  exact (Low.le_quad _ t).trans (h.two k hk)

theorem triple_le (h : Static F b) (hb : 0 ≤ b) (k : ℕ) (hk : 2^k ≤ R+1) :
    Low.quad (fun t : Fin (2^k) =>
      Low.startThree F (fun x => Cut.faceCell Cut.slabHeight k x = t)) ≤
        b * ((2:ℝ)^k)^(-(1/32):ℝ) := by
  rw [Lift.price_dyadic]
  refine Lift.quad_cells (θ := 9/20) (by norm_num) hb (fun _ => Low.startThree_nonneg _) ?_
  intro t
  have hl : k ≤ Nat.log 2 (R+1) := Nat.le_log_of_pow_le (by decide) hk
  exact h.three (some ⟨⟨k,Nat.lt_succ_of_le hl⟩,t⟩)

theorem marked (h : Static F b) (hb : 0 ≤ b) (hδ : δ ≤ 1/32) (I : Mark R) :
    norm 4 (Low.keep (fun _ y => Lift.test (I.label s w) y) (Matrix.of (F.two 0))) ≤
      b * I.size^δ ∧ Low.startThree F (Lift.test (I.label s w)) ≤ b * I.size^δ := by
  have h₁ {x : ℝ} (hx : δ ≤ x) : b * I.size^x ≤ b * I.size^δ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge I.size_pos I.size_le hx) hb
  exact ⟨(h.pair_le I).trans (h₁ hδ),(h.three I).trans (h₁ (by linarith))⟩

end Static

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
