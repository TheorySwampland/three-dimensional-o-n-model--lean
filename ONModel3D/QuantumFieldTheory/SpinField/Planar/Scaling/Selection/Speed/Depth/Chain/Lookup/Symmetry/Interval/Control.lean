module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Distance

/-! Keep the prescribed rate when passing to arbitrary measurable
equivariant rows in a strict subcell. A separate error measures how
far the reference table moves after one update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Reference MeasureTheory Filter Critical Stress
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Sensor (step)

variable {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A}
    {μ : FieldLaw 2} {P Q T : Reader A} {δ θ B a Δ : ℝ}
    {Γ : Reader A → Reader A} {m : ℕ} {K : Channel (width m) A}

def Controls (μ : FieldLaw 2) (φ : Group3 →* Equiv.Perm A) (T : Reader A)
    (δ θ : ℝ) (Γ : Reader A → Reader A) : Prop :=
  ∀ P Q, FiniteReadout φ P → FiniteReadout φ Q → Near μ T δ P → Near μ T δ Q →
    (∫ ω, Variation (signed (Γ P) (Γ Q)) ω ^ 2 ∂μ.toMeasure) ≤
      (∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure) * θ

theorem Controls.pair (h : Controls μ φ T δ θ Γ) (hp : FiniteReadout φ P)
    (hq : FiniteReadout φ Q) (hn : Near μ T δ P) (hm : Near μ T δ Q) :
    distance μ (Γ P) (Γ Q) ≤ Real.sqrt θ * distance μ P Q :=
  distance_mul (h P Q hp hq hn hm)

theorem Controls.extend (h : Controls μ φ T δ θ (step Δ K)) (hμ : ConformalLaw μ Δ)
    (ho : Interaction.OrthogonalLaw μ) (ha : a < 1/2)
    (hp : Inside P a) (hq : Inside Q a)
    (he : Letter.Packet.Field.Symmetry.Direction φ μ (masses P))
    (hf : Letter.Packet.Field.Symmetry.Direction φ μ (masses Q))
    (hn : Near μ T δ P) (hm : Near μ T δ Q) :
    distance μ (step Δ K P) (step Δ K Q) ≤ Real.sqrt θ * distance μ P Q := by
  obtain ⟨X,hX,hx⟩ := approximates hμ ho ha φ P hp he
  obtain ⟨Y,hY,hy⟩ := approximates hμ ho ha φ Q hq hf
  refine distance_mul (le_of_tendsto_of_tendsto
    (discrepancy_convergence (hx.step_limit hμ K) (hy.step_limit hμ K) 2)
    ((discrepancy_convergence hx hy 2).mul_const θ) ?_)
  filter_upwards [hn.eventually hx,hm.eventually hy] with n hn' hm'
  exact h _ _ (hX n) (hY n) hn' hm'

private theorem near_center (μ : FieldLaw 2) (T : Reader A) (hδ : 0 < δ) :
    Near μ T δ T := by
  simpa [Near,Variation,signed] using hδ

theorem Controls.image (h : Controls μ φ T δ θ Γ) (hδ : 0 < δ)
    (ht : FiniteReadout φ T) (hb : distance μ (Γ T) T ≤ B)
    (hp : FiniteReadout φ P) (hn : Near μ T δ P) :
    distance μ (Γ P) T ≤ Real.sqrt θ * 2 + B := by
  refine (triangle μ _ (Γ T) _).trans (add_le_add ?_ hb)
  exact (h.pair hp ht hn (near_center μ T hδ)).trans
    (mul_le_mul_of_nonneg_left (distance_bound μ P T) (Real.sqrt_nonneg _))

theorem Controls.image_inside (h : Controls μ φ T δ θ (step Δ K)) (hδ : 0 < δ)
    (ht : FiniteReadout φ T) (hb : distance μ (step Δ K T) T ≤ B)
    (hμ : ConformalLaw μ Δ) (ho : Interaction.OrthogonalLaw μ) (ha : a < 1/2)
    (hp : Inside P a) (he : Letter.Packet.Field.Symmetry.Direction φ μ (masses P))
    (hn : Near μ T δ P) :
    distance μ (step Δ K P) T ≤ Real.sqrt θ * 2 + B := by
  obtain ⟨X,hX,hx⟩ := approximates hμ ho ha φ P hp he
  have hy : Letter.Packet.Sensor.Approaches μ (fun _ => T) T :=
    .of_forall fun _ _ => tendsto_const_nhds
  refine (triangle μ _ (step Δ K T) _).trans (add_le_add ?_ hb)
  refine le_trans (b := Real.sqrt θ * distance μ P T) ?_
    (mul_le_mul_of_nonneg_left (distance_bound μ P T) (Real.sqrt_nonneg _))
  refine distance_mul (le_of_tendsto_of_tendsto
    (discrepancy_convergence (hx.step_limit hμ K) (hy.step_limit hμ K) 2)
    ((discrepancy_convergence hx hy 2).mul_const θ) ?_)
  filter_upwards [hn.eventually hx] with n hn'
  exact h _ _ (hX n) ht hn' (near_center μ T hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
end
