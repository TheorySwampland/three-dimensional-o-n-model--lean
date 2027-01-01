module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Series
import Mathlib.Tactic.Positivity

/-! Inside the central region both physical volumes read the very same conditional word probabilities from the same field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Real (log)
variable {N' L : ℕ} {τ γ : ℝ}

open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Quadratic (samples path)
variable {σ : ℝ} {v : A → ℂ → ℂ}

open Critical MeasureTheory
variable {μ : FieldLaw 2} {Y : Reader A} {P : ℕ → Sensor (Field 2) A} {r₀ : ℕ → ℕ}

def SharedTable (m : ℕ) (T : ℕ → Tilt A) :=
  ∀ᶠ N : ℕ in atTop, ∀ l ≥ N, ∀ V, inside V (central m N 1) →
    ∀ x, entries (T N).base V x = entries (T l).base V x

omit [Nonempty A] in
theorem shared_table [MeasurableSingletonClass A] (g : Geometry m H r u δ)
    (h : Placement.Installed μ Y r₀ P T) (hb : ∀ N, (T N).base = (P N).draw μ)
    (hr : ∀ᶠ N : ℕ in atTop, (width m:ℝ)^(N/2) ≤ r₀ N) :
    SharedTable m T := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.central_eq.and hr)
  filter_upwards [eventually_ge_atTop n] with N hN l hl V hv x
  have ht (i : ℕ) (hi : N ≤ i) (j : ↥V) : j.val ∈ box (r₀ i) := by
    have hh : 1 ≤ (width m:ℝ) := by linarith only [g.broad]
    apply Critical.mem_box_norm.mpr
    refine (hv _ j.property).trans ?_
    rw [central]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans
      ((pow_le_pow_right₀ hh (show N/2-1 ≤ i/2 by omega)).trans (hn i (hN.trans hi)).2)
  rw [hb,hb,Sensor.draw_entries,Sensor.draw_entries]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  refine prod_congr rfl fun i _ => ?_
  rw [(hn N hN).1 _ (ht N le_rfl i),(hn l (hN.trans hl)).1 _ (ht l hl i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
