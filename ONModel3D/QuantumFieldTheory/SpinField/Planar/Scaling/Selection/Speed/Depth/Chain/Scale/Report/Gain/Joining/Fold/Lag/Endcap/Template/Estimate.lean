module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Arithmetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Projection.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Response.Visit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Return from the clipped scalar column after applying the common annular estimate to the original product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Locality (Packed)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Fintype I]
    {m j n N k : ℕ} {S : Finset Site} {D : Set Site}
    {K : Channel (width m) A}
    {B E W r : ℝ}
open Density.Outward (Place Forecast)
open Relay.Layout (domain)
open Relay.Trace.Dilate (layer exact_layer exact_test)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C s d l : ℕ} {p : I → Site} {t t' : ℤ} {x : X}
    {hc : Meet.Mixing.Interior K} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X} {ε H M G Z σ : ℝ} {q n₀ : ℕ} {c : Site}

open Relay.Layout (Placed)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
local notation "S₀" => domain m (C*(2*j))
local notation "e₀" => fraction ε q
local notation "h₀" => price H q
local notation "W₀" => exp (price (3*e₀) q*j)
variable {V : X → X → (↥(box (j^2)) → A) → Direction}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6144 in
theorem estimate (hb : Baseline U s (-(j:ℤ))) (hu : Consistent U s (-(j:ℤ)))
    (col : I → Fin 2) (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hq : Fintype.card I ≤ q) (hn : q ≤ C*(2*j)) (hj : 1 ≤ j)
    (hN : 3 ≤ N) (hH : 0 ≤ H) (he : 0 < ε)
    (hs : Projection.Scope (j := j) K U V s (C*(2*j)) N n₀ k (j/2) G e₀ σ h₀ Z (M+1))
    (a : Locations m C (2*j) d l p)
    (hf : ∀ i, Leg hc mark hb x k (Arm.test e₀ k j) (exp (H*j))
      (exp (-ask H q Z*j)) (exp (3*e₀*j)) (a.positioned i))
    (hr : Response.Returns (j := j) (S := S₀) (table hb S₀ x) (V x y) k σ (h₀+1) (M+1))
    (u : Placed m N (C*(2*j)) l 0) (hl : n₀ ≤ l) (hl' : 1 ≤ l)
    (hstart : (width m:ℝ)^(j/2) ≤ ‖c‖)
    (hgate : 16*(l:ℝ) ≤ ‖c‖) (hpos : ‖c‖ ≤ exp (G*j)) :
    testNorm k 1 (value mark U s j V x y d p col c) ≤
      exp (ε*j)*(‖c‖^3)⁻¹*((l:ℝ)/‖c‖)^Gap.exponent k + exp (-M*j) := by
  have he' := fraction_mem he q
  have hv : StatisticalMechanics.move c (box (j^2)) ⊆ S₀ := by
    rw [← Nat.mul_assoc]
    exact Locality.moved hpos (by rw [Nat.mul_assoc]; exact hs.1)
  have hw := a.price u hN hn hq hj col hH he'.1 hf
  have hz := hr hv _ (original he'.1 he'.2 hw)
  have hw₀ : 1 ≤ W₀ := one_le_exp_iff.mpr
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) he'.1.le)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hp := hs.2 hb x y hx hy l hl u l (Nat.one_le_cast.mpr hl') le_rfl c hstart hgate
    hpos hv _ hw₀ _ hw
  rw [ambient hb hu mark col d (fun i => (a.positioned i).point) V x y hv,mul_assoc (exp (ε*j))]
  rw [mul_assoc (exp (4*e₀*j)*W₀)] at hp
  exact total (B := (‖c‖^3)⁻¹*((l:ℝ)/‖c‖)^Gap.exponent k) (q := q) hj (by positivity) hz hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
