module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Heat
import Mathlib.Tactic.Positivity

/-! Pass from heat decay of the moving field to the kernel bound with its fixed signed symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed

open Critical MeasureTheory Reference
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Track fraction shrink shrink_eq within beyond band
  tiled component_mem add_tangent variation_cost)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent)
open Meet.Reading (Hilbert)
open Carrier.Balance (NormLE FixedOn)
open Spectrum (Base Admitted)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n k j r t : ℕ} {q : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {x : Base β K q} {F : Hilbert q}
    {R s : Spacing} {α κ d D c C b B e E : ℝ}
    {H X Z : Field 2 → ℝ} {V : Field 2 → A → ℝ} {Y : ℕ → Field 2 → ℝ}

open Spherical
open Critical.Interaction (Kernel)
open Lifting (Frame)
open Joining.Packet.Scene (word)
open Real (exp)

variable {L : Kernel 2} {U : Source} {a a' N : ℕ}
    {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] {f : Frame x Z₀}

theorem Rates.kernel (h : Rates m R κ α d C B a c E)
    (ha : 0 ≤ α) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (v : Scene x R κ) {u : Spherical.Data v.μ L v.Δ} {hg : Generates U v.μ}
    (hk : 2 ≤ k) (hd : Heat.Decay u hg R m α (2*k) C)
    (hp : Damped v.μ v.u β (G v.Δ K v.W) k d B)
    (w : f.Coordinates a' N D)
    (hh : ∀ r V, Admitted x V → FixedOn x.strict r V → w.read r V = 0 →
      Heat.High u hg (v.cylinder (word x r V)) α)
    (he : e ≤ c) (hb : a ≤ a') (hl : E ≤ D) : w.Kernel k e := by
  intro r V hv hr hw M hm t
  have hf := v.fades_of_high ha hC hd (hh r V hv hr hw)
  refine (h v hk hp r V hv hr hf M hm t).mono ?_
  have hD := hE.trans hl
  have hM := lpNorm_nonneg.trans hm.2
  have h₁ := pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg r : (0:ℝ) ≤ r)) hb
  have h₂ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right he
    (Nat.cast_nonneg t : (0:ℝ) ≤ t)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hl h₁ (by positivity) hD)
    h₂ (by positivity) (by positivity)) hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed
end
