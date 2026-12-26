module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Gate.Pass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Step.Static
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Start.Static

/-! At the empty prefix all changes vanish and the static charge is
already small. Thus the preceding prefix satisfies the same weak tests
even when the common stop is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ}

theorem changes_zero {V : Type} [Fintype V] [DecidableEq V] {F : Low.Flow V K} (h : F.τ = 0)
    (γ : Fin K → ℝ) (site : Fin K → V) (start : V → Fin m → ℕ) (e : V → ℕ) (I : V → Prop) :
    Low.changes F γ site start e I = 0 := by
  have h₂ (e : V → ℕ) : F.frozenTwo e = Matrix.of (F.two 0) := by
    ext x y
    simp [Low.Flow.frozenTwo,h]
  have h₃ (e : V → ℕ) : F.frozenThree e = Low.initThree F := by
    ext x y
    simp [Low.Flow.frozenThree,Low.initThree,h]
  have hs (e : V → ℕ) : (F.still γ site).frozenTwo e = Matrix.of (F.two 0) := by
    ext x y
    simp [Low.Flow.frozenTwo,Low.Flow.still,h]
  have hz {X Y : Type} (P : X → Y → Prop) : Low.keep P 0 = 0 := by ext; simp [Low.keep]
  simp [Low.changes,Low.gapTwo,Low.gapThree,Low.gapRest,Low.changeTwo,Low.changeThree,
    h₂,h₃,hs,hz,Low.root,Schatten.norm_zero (by norm_num : (1:ℝ) < 2),
    Schatten.norm_zero (by norm_num : (1:ℝ) < 4)]

theorem level_le (k : Level R) : level k ≤ 1 := by
  rw [level,Lift.price_dyadic]
  exact Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

theorem pass_zero (hZ : Static ((D.family S).F ξ) b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb' : b ≤ a/100) : D.Pass S ξ 0 (Nat.zero_le _) δ a := by
  have h₀ : (D.segment S ξ 0 (Nat.zero_le _)).τ = 0 := rfl
  constructor
  · intro I
    rw [changes_zero h₀]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg I.size_pos.le _)
  · intro k
    refine (Low.phase_zero ((D.family S).law.symmetric ξ |>.cut (Nat.zero_le _)) h₀
      D.step D.start (D.g S ξ) _).trans ?_
    refine (hZ.two k.val (first_level k)).trans ?_
    rw [← level_sq]
    exact mul_le_mul hb' (mul_le_of_le_one_left (level_pos k).le (level_le k))
      (mul_nonneg (level_pos k).le (level_pos k).le) (hb.trans hb')

/-- The preceding prefix used to control all rows and the last static step. -/
theorem previous (hZ : Static ((D.family S).F ξ) b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb' : b ≤ a/100) (hi : ∀ k < S.time ξ, D.inside δ a k ξ) :
    D.Pass S ξ (S.time ξ - 1) (Nat.sub_le _ _) δ a := by
  rcases Nat.eq_zero_or_pos (S.time ξ) with h | h
  · have he : S.time ξ - 1 = 0 := by omega
    simp only [he]
    exact pass_zero hZ ha hb hb'
  · have ht : S.time ξ - 1 < S.time ξ := by omega
    exact pass_of_inside (hi _ ht) (ht.trans_le (S.le ξ)) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
