module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Specialize the cut estimate to the initial ring containing the ordinary word and all its two-point references. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j C k : ℕ} {c : Site}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}

open Meet (PositiveScale depth)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {T : ℕ → ℕ} {w P : ℕ → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {G ε M B J R σ Z : ℝ} {s n₀ : ℕ}

open Locality (Packed)

def Cut (K : Channel (width m) A) (Q : Model (↥(domain m (C*j)) → A))
    (N k n : ℕ) (c : Site) (ε J B Z M R : ℝ) (F : (↥(domain m (C*j)) → A) → Direction) : Prop :=
  ∀ X : (↥(domain m (C*j)) → A) → Direction,
    Packed K Q (C*j) N k (Arm.test ε k j)
      ↑(TreeJet.Layout.inner m ((C*j)^N) (Locality.start m j) 0) X (exp (B*j)) (exp (-Z*j))
      (Density.Still.charge J (6*ε) j n) →
    testNorm k 1 (Q.law (X * Relay.center Q F)) ≤
      exp (4*ε*j)*Density.Still.charge J (6*ε) j n*(‖c‖^3)⁻¹*(R/‖c‖)^Gap.exponent k + exp (-M*j)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Scope.cut (h : Scope (j := j) K U (V s j) s (C*j) N n₀ k j G ε σ B Z M)
    (he : 0 ≤ ε) (hJ : 1 ≤ J)
    (u : Placed m N (C*j) (Locality.start m j) 0) (hd : n₀ ≤ Locality.start m j)
    (hb : Baseline U s (-(j:ℤ))) (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hR : 1 ≤ R) (hr : (Locality.start m j:ℝ) ≤ R)
    (hfar : (200:ℝ)^(2*(k+1))*R ≤ ‖c‖) (hpos : ‖c‖ ≤ exp (G*j))
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ domain m (C*j)) (n : ℕ) :
    let Q := table hb (domain m (C*j)) x
    Cut (C := C) (j := j) K Q N k n c ε J B Z M R
      ((Relay.Truncate.cut k (exp (σ*j)) ∘ V s j x y) ∘ crop hv) := by
  have hgate := Gap.gate hr hfar
  have hstart : (width m:ℝ)^j ≤ ‖c‖ := by
    have hf : (Locality.start m j:ℝ) ≤ ‖c‖ :=
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans hgate
    exact le_trans (by exact_mod_cast Locality.first m j) hf
  exact h.2 hb x y hx hy _ hd u R hR hr c hstart hgate hpos hv _
    (Locality.charge_one hJ he j n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Projection
end
