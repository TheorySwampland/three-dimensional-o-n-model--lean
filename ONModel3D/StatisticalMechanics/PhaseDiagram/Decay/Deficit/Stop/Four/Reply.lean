module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Process

/-! From exposed fourth cumulants to all low-response budgets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (lowMass shifted Mark Layout)

variable {V : Type} [Fintype V] [DecidableEq V] {K m d : ℕ}
  {site : Fin K → V} {I : Option (Set V)}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : Walk μ K}
  {S : Low.Stop T} {Q : V → Ω → ℝ} {v : Fin K → Record K → Ω → ℝ}
  {γ : Fin K → Record K → ℝ} {ξ : Record K}

omit [Fintype V] in
theorem report_eq (B : One.Column S V) (m : ℕ) (I : Option (Set V)) (ξ : Record K) :
    Lift.sheet B.site m I (S.reported B.Q 3 ξ) =
      Lift.sheet B.site m I (thermal S B.Q B.site B.γ ξ) +
        Lift.sheet B.site m I (shifted S B.Q B.v 3 ξ) := by
  ext k z
  have h := Low.upTo_split B.hQ (fun k => B.hv k ξ) (S.good ξ) (fun k => B.signal_eq k ξ)
    k (Lift.sites z)
  simp only [Lift.sheet,Lift.tagged,Lift.kernel,of_apply,Matrix.add_apply,Low.Stop.reported,
    thermal,shifted_eq,h,mul_add]
  split_ifs <;> simp

variable {R J ℓ : ℕ} {s w p δ b C D E z σ : ℝ} {Λ : Scale ↥(slab s w R)}
  {B : One.Column S ↥(slab s w R)}

theorem sheet_bound (hp : 1 ≤ p) (h : Joint.Majorants S B.Q B.site m J Λ p δ b C)
    (hr : Layout Λ J ℓ δ) (hE : 0 ≤ E)
    (he : ∀ ξ, ∑ k : Fin K with k.val < S.time ξ, T.mean k.val ξ (fun ω => B.v k ξ ω^2) ≤ E^2)
    (ht : ∀ U : Mark R, Joint.One S.chance.tree p δ b D U (fun ξ =>
      norm 2 (Lift.sheet B.site m (U.label s w) (thermal S B.Q B.site B.γ ξ))))
    (U : Mark R) : Joint.One S.chance.tree p δ b (D+3*E*C) U (fun ξ =>
    norm 2 (Lift.sheet B.site m (U.label s w) (S.reported B.Q 3 ξ))) := by
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hx := h.shifted hr (le_refl 3) B.hQ B.hv hp' hE he U
  exact ((ht U).add hp hx).le hp'.le (fun _ => norm_nonneg _ _) fun ξ => by
    rw [report_eq B]
    exact norm_add_le (by norm_num) _ _

theorem replies (hp : 1 ≤ p) (hb : 0 ≤ b) (h : Joint.Majorants S B.Q B.site m J Λ p δ b C)
    (hr : Layout Λ J ℓ δ) (hE : 0 ≤ E)
    (he : ∀ ξ, ∑ k : Fin K with k.val < S.time ξ, T.mean k.val ξ (fun ω => B.v k ξ ω^2) ≤ E^2)
    (ht : ∀ U : Mark R, Joint.One S.chance.tree p δ b D U (fun ξ =>
      norm 2 (Lift.sheet B.site m (U.label s w) (thermal S B.Q B.site B.γ ξ))))
    (hσ : 4*(3*E*C) ≤ σ) (hz : 4*D ≤ z) (hz' : D+3*E*C ≤ z) :
    Joint.Replies S B.Q B.site m B.γ B.v p δ b z σ := by
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hx (d : ℕ) [NeZero d] (hd : d ≤ 3) (U : Mark R) :=
    ((h.shifted hr hd B.hQ B.hv hp' hE he U).scale hp' (by norm_num : (0:ℝ) ≤ 4)).mono hb hσ
  exact
    { first := fun U => (hx 1 (by decide) U).le hp'.le (fun _ => norm_nonneg _ _) (fun _ => first_le)
      second := fun U => (hx 2 (by decide) U).le hp'.le (fun _ => norm_nonneg _ _) (fun _ => second_le)
      third := fun U => (hx 3 le_rfl U).le hp'.le (fun _ => norm_nonneg _ _) (fun _ => third_le)
      four := fun U _ ht' => (((ht U).scale hp' (by norm_num : (0:ℝ) ≤ 4)).mono hb hz).le
        hp'.le (fun _ => norm_nonneg _ _) (fun _ => four_le ht')
      sheet := fun U => (sheet_bound hp h hr hE he ht U).mono hb hz' }

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
