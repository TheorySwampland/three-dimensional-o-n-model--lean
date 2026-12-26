module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Inside

/-! Live majorants and the moment of all cumulative losses from the same threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable (P : Board μ s w R K J)

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {a p δ B t : ℝ}
  {f : ℕ → Record K → Prop} {hp : 0 < p} {ht : 0 < t}

/-- Before the stop, all interior tests hold. -/
def Ready (S : Low.Stop P.T) (f : ℕ → Record K → Prop) (a δ : ℝ) : Prop :=
  ∀ ξ, ∀ k < S.time ξ, P.inside f a δ k ξ

theorem Ready.charge_le (h : Ready (P := P) S f a δ) (I : Mark R)
    (ξ : Record K) (k : ℕ) (hk : k < S.time ξ) : P.charge a I k ξ ≤ width δ I :=
  ((h ξ k hk (hk.trans_le (S.le ξ))).1 I).le

theorem Ready.early (h : Ready (P := P) S f a δ) (I I' : Mark R)
    (ξ : Record K) (k : ℕ) (hk : k < S.time ξ) :
    P.stack I I' k ξ ≤ width δ I * width δ I' :=
  ((h ξ k hk (hk.trans_le (S.le ξ))).2.1 I I').le

theorem Ready.fixed (h : Ready (P := P) S f a δ) (ξ : Record K) (k : ℕ)
    (hk : k < S.time ξ) : f k ξ := (h ξ k hk (hk.trans_le (S.le ξ))).2.2

theorem charge_moment (h : ((P.price f a S).tests hp δ ht).Bounded S.chance.tree B)
    (ha : 0 ≤ a) (hp' : 1 ≤ p) (hB : 1 ≤ B) (I : Mark R)
    {Z : Record K → ℝ} (h₀ : ∀ ξ, 0 ≤ Z ξ) (hle : ∀ ξ,
      Z ξ ≤ P.charge a I (S.time ξ) ξ + allowance a I + I.size^δ) :
    S.chance.tree.moment p Z ≤ (a+2) * B * I.size^δ := by
  let T := S.chance.tree
  let Y := (P.price f a S).diag I
  let c := allowance a I + I.size^δ
  have hc : 0 ≤ c := add_nonneg (allowance_nonneg ha _) (Real.rpow_nonneg I.size_pos.le _)
  have h₁ : T.moment p Z ≤ T.moment p (fun ξ => Y ξ + c) :=
    moment_le hp.le h₀ fun ξ => by unfold c; rw [← add_assoc]; exact hle ξ
  have h₂ := T.moment_add_le hp' Y (fun _ => c)
  rw [T.moment_const hp,abs_of_nonneg hc] at h₂
  refine (h₁.trans h₂).trans ((add_le_add (Price.diagonal h I) (add_le_add
    (allowance_le ha δ I) le_rfl)).trans ?_)
  have h₃ : 0 ≤ I.size^δ := Real.rpow_nonneg I.size_pos.le _
  have h₄ := mul_le_mul_of_nonneg_right hB (mul_nonneg (show 0 ≤ a+1 by positivity) h₃)
  linarith

theorem waste_moment (h : ((P.price f a S).tests hp δ ht).Bounded S.chance.tree B)
    (ha : 0 ≤ a) (hp' : 1 ≤ p) (hB : 1 ≤ B) (I : Mark R) :
    S.chance.tree.moment p (fun ξ => P.waste I (S.time ξ) ξ) ≤ (a+2)*B*I.size^δ :=
  charge_moment h ha hp' hB I (fun _ => Real.sqrt_nonneg _) fun ξ =>
    (P.waste_le_charge a I _ ξ).trans (le_add_of_nonneg_right (Real.rpow_nonneg I.size_pos.le _))

theorem Ready.diagonal (h : Ready (P := P) S f a δ) (ha : 0 ≤ a) (hp' : 1 ≤ p)
    (hδ : 0 ≤ δ) (hB : 1 ≤ B)
    (hw : ((P.price f a S).tests hp δ ht).Bounded S.chance.tree B) (I : Mark R) :
    ∃ D : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ,
      (∀ ξ, (D ξ).PosSemidef) ∧
      (∀ ξ, ∀ j : Fin K, j.val < S.time ξ → Below (P.current I ξ j) (D ξ)) ∧
      One S.chance.tree p δ B (a+2) I (fun ξ => √(norm 4 (D ξ))) := by
  choose D hD h₁ h₂ h₃ using fun ξ => common_before (P.current_pos I ξ) (S.time ξ)
    (Real.rpow_pos_of_pos I.size_pos δ)
  refine ⟨D,hD,fun ξ j hj => h₁ ξ j hj,fun _ => Real.sqrt_nonneg _,fun ξ => ?_,
    charge_moment hw ha hp' hB I (fun _ => Real.sqrt_nonneg _) fun ξ =>
      (h₂ ξ).trans (add_le_add_left (P.common_le_charge a I _ ξ) _)⟩
  have h₄ := h₃ ξ (width δ I + allowance a I) (fun j hj =>
    (P.common_le_charge a I j ξ).trans (add_le_add_left (h.charge_le I ξ j hj) _))
    (add_nonneg (width_pos _ _).le (allowance_nonneg ha _))
  have h₅ := allowance_le ha (δ/2) I
  have h₆ := Real.rpow_le_rpow_of_exponent_ge I.size_pos I.size_le
    (show δ/2 ≤ δ by linarith)
  unfold width at h₄
  linarith

/-- The active diagonal blocks needed by the insertion estimates. -/
theorem majorants (a : ℝ) (ha : 0 ≤ a) : ∃ C > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {p δ B t : ℝ}
    {f : ℕ → Record K → Prop} {hp : 0 < p} {ht : 0 < t},
    Ready (P := P) S f a δ → 1 ≤ p → 0 ≤ δ → 1 ≤ B →
    ((P.price f a S).tests hp δ ht).Bounded S.chance.tree B →
      Majorants S P.Q P.site P.m J P.Λ p δ B C := by
  obtain ⟨A,hA,h⟩ := majorants_of_cut
  exact ⟨A*(a+2),by positivity,fun {_} _ {_ _ _ _ _ _ _ _ _ _ _ _ _ hp _} hh hp' hδ hB hw =>
    h _ _ _ _ _ _ hp (hh.diagonal ha hp' hδ hB hw)⟩

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
