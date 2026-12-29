module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Derivative

/-! Pass a quadratic contraction on finite readouts to arbitrary
pairs of local readers in the open neighborhood of one reference
table. The neighborhoods are measured before each update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Stress
open Meet.Restart.Tagged
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m : ℕ}
    {Δ a δ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {P Q U : Reader A}

def masses (P : Reader A) (ω : Field 2) (b : A) := (P.law ω).mass b

theorem at_origin (h : Symmetry.Almost φ μ P) : Symmetry.Direction φ μ (masses P) := by
  filter_upwards [h] with ω hω
  intro g b
  simpa only [origin,Omit.site_zero,masses] using hω g 0 b

def FiniteReadout (φ : Group3 →* Equiv.Perm A) (P : Reader A) : Prop :=
  (∀ b, ∃ X : Recovery.Layer.Match.Sphere.Row, X.localCell ∧
    ∀ ω, (P.law ω).mass b = X.apply ω) ∧
  ∀ g ω b, (P.law (Omit.transform g ω)).mass ((φ g).symm b) = (P.law ω).mass b

def Approximates (μ : FieldLaw 2) (a : ℝ) (φ : Group3 →* Equiv.Perm A) : Prop :=
  ∀ P : Reader A, Inside P a → Symmetry.Direction φ μ (masses P) →
    ∃ X : ℕ → Reader A, (∀ n, FiniteReadout φ (X n)) ∧ Sensor.Approaches μ X P

def Near (μ : FieldLaw 2) (U : Reader A) (δ : ℝ) (P : Reader A) : Prop :=
  (∫ ω, Variation (signed P U) ω ∂μ.toMeasure) < δ

def Contracts (μ : FieldLaw 2) (Δ : ℝ) (K : Channel (width m) A) (P Q : Reader A) : Prop :=
  (∫ ω, Variation (signed (Sensor.step Δ K P) (Sensor.step Δ K Q)) ω ^ 2 ∂μ.toMeasure) ≤
    (∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure)/4

def Trial (μ : FieldLaw 2) (Δ : ℝ) (K : Channel (width m) A)
    (φ : Group3 →* Equiv.Perm A) (U : Reader A) (δ : ℝ) : Prop :=
  ∀ P Q, FiniteReadout φ P → FiniteReadout φ Q →
    Near μ U δ P → Near μ U δ Q → Contracts μ Δ K P Q

theorem Near.eventually {X : ℕ → Reader A} (h : Near μ U δ P)
    (hx : Sensor.Approaches μ X P) : ∀ᶠ n in atTop, Near μ U δ (X n) := by
  have hu : Sensor.Approaches μ (fun _ => U) U := .of_forall fun _ _ => tendsto_const_nhds
  have ht := discrepancy_convergence hx hu 1
  simp only [pow_one] at ht
  exact ht.eventually_lt_const h

theorem Trial.contract (h : Trial μ Δ K φ U δ) (hμ : ConformalLaw μ Δ)
    (ha : Approximates μ a φ)
    (hp : Inside P a) (hq : Inside Q a)
    (he : Symmetry.Direction φ μ (masses P)) (hf : Symmetry.Direction φ μ (masses Q))
    (hn : Near μ U δ P) (hm : Near μ U δ Q) :
    Contracts μ Δ K P Q := by
  obtain ⟨X,hX,hx⟩ := ha P hp he
  obtain ⟨Y,hY,hy⟩ := ha Q hq hf
  refine le_of_tendsto_of_tendsto
    (discrepancy_convergence (hx.step_limit hμ K) (hy.step_limit hμ K) 2)
    ((discrepancy_convergence hx hy 2).div_const 4) ?_
  filter_upwards [hn.eventually hx,hm.eventually hy] with n hn' hm'
  exact h _ _ (hX n) (hY n) hn' hm'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
