module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.One

/-! The weak and strong bounds for all heat blocks including the last live step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

variable {p δ B t : ℝ} {hp : 0 < p} {ht : 0 < t}

theorem Price.heat_bound {T : Schatten.Tree (Record K)} {X : Price K R}
    (h : (X.tests hp δ ht).Bounded T B) (hB : 1 ≤ B) (I I' : Mark R)
    (hw : ∀ ξ, X.heat I I' ξ ≤ 3 * width δ I * width δ I') :
    Two T p δ B 3 I I' (X.heat I I') := by
  have hl : T.moment p (X.heat I I') ≤ B^1 * (width δ I * (width δ I * width δ I')) :=
    h (.inr (.inl (I,I')))
  have hr : T.moment p (X.heat I I') ≤ B^1 * (width δ I' * (width δ I * width δ I')) :=
    h (.inr (.inr (.inl (I,I'))))
  have hb : T.moment (p/2) (X.heat I I') ≤
      B^2 * (width δ I * width δ I' * (width δ I * width δ I')) :=
    h (.inr (.inr (.inr (.inl (I,I')))))
  have hx := width_pos δ I
  have hy := width_pos δ I'
  refine ⟨X.heat_nonneg I I',hw,hl.trans ?_,hr.trans ?_,hb.trans ?_⟩
  · rw [← width_mul δ I]
    change _ ≤ 3 * B * (width δ I * width δ I) * width δ I'
    nlinarith only [show 0 ≤ B * (width δ I * (width δ I * width δ I')) by positivity]
  · rw [← width_mul δ I']
    change _ ≤ 3 * B * width δ I * (width δ I' * width δ I')
    nlinarith only [show 0 ≤ B * (width δ I' * (width δ I * width δ I')) by positivity]
  · rw [← width_mul δ I,← width_mul δ I']
    nlinarith only [show 0 ≤ B^2 * (width δ I * width δ I' * (width δ I * width δ I')) by positivity]

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {a l e : ℝ}
  {f : ℕ → Record K → Prop} {g : Fin K → Record K → ℝ}

theorem last_heat (h : Many R J P.m P.Λ.v l δ) (hR : P.Λ.T = R)
    (hQ : ∀ x ω, |P.Q x ω| ≤ 1) (hw : ∀ k : Fin K, ∀ ξ, k.val < S.time ξ →
      P.T.wide k.val ξ (fun _ => 1) ≤ 2)
    (hg : ∀ k ξ, 0 ≤ g k ξ ∧ g k ξ^2 ≤ l/P.m)
    (hl : LowerBound S P.Q P.site P.m J P.Λ g p δ B e) (he : e ≤ 1)
    (I I' : Mark R) (k : Fin K) (ξ : Record K) (hk : k.val < S.time ξ) :
    norm 4 (P.block I I' k ξ) ≤ 2 * (width δ I * width δ I') := by
  let F (j : Fin K) := fun x y => P.T.heat P.Q j ξ x y - P.rise j ξ (g j ξ) x y
  let N := noiseMatrix (J := J) P.site P.m P.Λ.A P.Λ.L P.Λ.T P.Λ.height P.Λ.v
    (I.label s w) (I'.label s w) (fun j => if j.val < S.time ξ then F j else 0)
  have h₁ : norm 4 (rowAt k N) ≤ e * width δ I * width δ I' :=
    (rowAt_le _ _).trans ((hl I I').weak ξ)
  have h₂ : P.block I I' k ξ = rowAt k N +
      raise Report.final (P.coeff I) (P.coeff I') Report.table k (P.rise k ξ (g k ξ)) := by
    have h₃ : rowAt k N = raise Report.final (P.coeff I) (P.coeff I') Report.table k (F k) := by
      ext a b
      simp only [N,rowAt,noiseMatrix,of_apply,ite_eq_left hk]
      rfl
    rw [h₃,← Schatten.raise_add]
    simp only [F,sub_add_cancel,block]
  have h₃ := rise_small h hR hQ hw k ξ hk (hg k ξ).1 (hg k ξ).2 I I'
  rw [h₂]
  refine (Schatten.norm_add_le (by norm_num) _ _).trans ((add_le_add h₁ h₃).trans ?_)
  linarith [mul_le_mul_of_nonneg_right he (mul_nonneg (width_pos δ I).le (width_pos δ I').le)]

theorem Ready.heat (hr : Ready (P := P) S f a δ) (hB : 1 ≤ B)
    (hb : ((P.price f a S).tests hp δ ht).Bounded S.chance.tree B)
    (h : Many R J P.m P.Λ.v l δ) (hR : P.Λ.T = R)
    (hQ : ∀ x ω, |P.Q x ω| ≤ 1) (hw : ∀ k : Fin K, ∀ ξ, k.val < S.time ξ →
      P.T.wide k.val ξ (fun _ => 1) ≤ 2)
    (hg : ∀ k ξ, 0 ≤ g k ξ ∧ g k ξ^2 ≤ l/P.m)
    (hl : LowerBound S P.Q P.site P.m J P.Λ g p δ B e) (he : e ≤ 1) :
    HeatBound S P.Q P.site P.m J P.Λ p δ B 3 := by
  intro I I'
  refine Price.heat_bound hb hB I I' fun ξ => ?_
  change P.stack I I' (S.time ξ) ξ ≤ _
  cases ht' : S.time ξ with
  | zero =>
    rw [P.stack_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (width_pos _ _).le) (width_pos _ _).le
  | succ k =>
    have hk : k < S.time ξ := ht'.symm ▸ Nat.lt_succ_self k
    let j : Fin K := ⟨k,hk.trans_le (S.le ξ)⟩
    refine (P.stack_add I I' j ξ).trans ((add_le_add (hr.early I I' ξ k hk)
      (last_heat h hR hQ hw hg hl he I I' j ξ hk)).trans_eq ?_)
    ring

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
