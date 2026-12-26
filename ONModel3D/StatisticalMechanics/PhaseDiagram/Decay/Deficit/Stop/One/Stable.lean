module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Change

/-! Absorption at the second moment and the change of a normalized observable,
positive/active.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

namespace Column

variable (B : Column S V) (P : Panel B.site m J Λ ι) (I : Option (Set V))

local notation "c" => weight B.site m J Λ I

theorem close_distance {x y z u a C D q t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hC : 0 < C) (hD : 0 < D) (hq : 0 ≤ q)
    (hq₁ : q ≤ 1) (hq₂ : q ≤ 1 / (6*C)) (ht : t ≤ q) (ha : a ≤ q * (1+y))
    (he : x+y ≤ C * (z + 3*a)) (hu : u ≤ D * (t*x + 3*a)) :
    u ≤ D * (3 + 18*C) * (1+z) * q := by
  have hl : 6*C*q ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hq₂
  have h₁ : x+y ≤ 2*C * (z+3) := by
    linarith only [he,mul_le_mul_of_nonneg_left ha hC.le,
      mul_le_mul_of_nonneg_right hl hy,mul_le_mul_of_nonneg_left hq₁ hC.le,hx]
  have h₂ : t*x + 3*a ≤ q * (3 + 3*(x+y)) := by
    linarith only [mul_le_mul_of_nonneg_right ht hx,ha,mul_nonneg hq hx]
  have h₃ : 3 + 3*(x+y) ≤ (3 + 18*C) * (1+z) := by
    linarith only [h₁,hz,mul_nonneg hC.le hz]
  exact hu.trans ((mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left h₃ hq)) hD.le).trans_eq (by ring))

/-- A small deterministic bound, with the square function allowed on the right, suffices. -/
theorem response_stable : ∃ ε > 0, ∃ C > 0,
    ∀ {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
      {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
      {Λ : Scale V} {τ : ℝ} {B : Column S V} {P : Panel B.site m J Λ ι} {I : Option (Set V)}
      {a : Record K → ℝ}, B.Meter P I τ a →
      ∀ q z : ℝ, 0 ≤ q → q ≤ ε → strength Λ.v τ ≤ q →
      let w := weight B.site m J Λ I
      (∀ ξ, ‖B.path w 0 ξ‖ ^ 2 ≤ z) →
      (∀ ξ, a ξ ^ 2 ≤ q * (1 + B.pulse w ξ ^ 2)) →
      S.chance.tree.mean (fun ξ => B.distance w ξ ^ 2) ≤ C * (1+z) * q := by
  obtain ⟨ε,hε,C,hC,h₁⟩ := moment (le_refl (2:ℝ))
  obtain ⟨D,hD,h₂⟩ := distance_estimate
  refine ⟨min ε (min 1 (1 / (6*C))),by positivity,D * (3 + 18*C),by positivity,?_⟩
  intro Ω V ι _ μ J K m T S _ _ _ Λ τ B P I a h q z hq hq' ht w hz ha
  let t := S.chance.tree
  have hb := h₁ h (ht.trans (hq'.trans (min_le_left _ _)))
  dsimp only at hb
  simp only [square] at hb
  have h₃ : t.mean (fun ξ => ‖B.path w 0 ξ‖ ^ 2) ≤ z :=
    (Schatten.Tree.mean_mono hz).trans_eq (t.mean_const z)
  have h₄ := Schatten.Tree.mean_mono (T := t) ha
  rw [t.mean_mul,t.mean_add,t.mean_const] at h₄
  have hz' : 0 ≤ z := (Schatten.Tree.mean_nonneg fun ξ => sq_nonneg _).trans h₃
  have hq'' := hq'.trans (min_le_right _ _)
  refine close_distance (Schatten.Tree.mean_nonneg fun _ => sq_nonneg _)
    (Schatten.Tree.mean_nonneg fun _ => sq_nonneg _) hz' hC hD hq
    (hq''.trans (min_le_left _ _)) (hq''.trans (min_le_right _ _)) ht h₄ ?_ (h₂ h)
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add h₃ le_rfl) hC.le)

/-- The change used in the two-column argument is bounded by the same maximal estimate. -/
theorem final_le {act : ℕ → Record K → Prop} (ht : ∀ ξ, S.time ξ = Schatten.clock act K ξ) :
    S.chance.tree.mean (Joint.variation (Report.final (J := J)) c Report.table act
      (T.single B.Q B.F)) ≤ S.chance.tree.mean (fun ξ => B.distance c ξ ^ 2) := by
  refine Schatten.Tree.mean_mono fun ξ => ?_
  rw [Joint.variation,← B.halted c ht (le_refl K) ξ,← B.halted c ht (Nat.zero_le K) ξ]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_distance c ξ le_rfl) 2

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
