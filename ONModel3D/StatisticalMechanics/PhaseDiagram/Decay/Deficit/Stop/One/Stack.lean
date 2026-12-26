module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Unmarked

/-! Stacked costs of marked scalar columns. Their square-function estimates are uniform
in the order windows and deterministic time and grade multipliers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {B : Column S ↥(slab s w R)}

def Stack (B : Column S ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R))
    (p δ b C : ℝ) (F : Stream K ↥(slab s w R)) : Prop :=
  ∀ U : Mark R, Joint.One S.chance.tree p δ b C U (fun ξ =>
    norm 4 (Lift.pulse B.site m J Λ (U.label s w) (F ξ)))

namespace Stack

variable {F G : Stream K ↥(slab s w R)} {D : ℝ}

theorem mono (h : Stack B m J Λ p δ b C F) (hb : 0 ≤ b) (hC : C ≤ D) :
    Stack B m J Λ p δ b D F :=
  fun U => (h U).mono hb hC

theorem add (h : Stack B m J Λ p δ b C F) (h' : Stack B m J Λ p δ b D G)
    (hp : 1 ≤ p) :
    Stack B m J Λ p δ b (C+D) (F+G) := by
  intro U
  refine ((h U).add hp (h' U)).le (by linarith) (fun _ => norm_nonneg _ _) fun ξ => ?_
  rw [Pi.add_apply,pulse_add]
  exact Schatten.norm_add_le (by norm_num) _ _

theorem neg (h : Stack B m J Λ p δ b C F) (hp : 0 ≤ p) : Stack B m J Λ p δ b C (-F) := by
  intro U
  refine (h U).le hp (fun _ => norm_nonneg _ _) fun ξ => ?_
  rw [Pi.neg_apply,pulse_neg,Schatten.norm_neg (by norm_num)]

theorem bound (h : Stack B m J Λ p δ b C G) (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ ξ k x, |F ξ k x ()| ≤ c * |G ξ k x ()|) :
    Stack B m J Λ p δ b (c*C) F :=
  fun U => ((h U).scale hp hc).le hp.le (fun _ => norm_nonneg _ _)
    fun ξ => pulse_bound hc _ _ (hF ξ)

theorem bands (h : Stack B m J Λ p δ b C F) (hr : Layout Λ J ℓ δ)
    {e : ℝ} (he : e ≤ Λ.A/2 * (δ/2)) (ξ : Record K) :
    Lift.Bands Λ ℓ (fun I => Lift.pulse B.site m J Λ I (F ξ)) (2*4^(δ/2)*C) e :=
  (Lift.marked_pulse _ _ _ _ _).of_marks hr.rank hr.height hr.coord
    (div_nonneg hr.positive.le zero_le_two) he fun U => (h U).weak ξ

end Stack

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
