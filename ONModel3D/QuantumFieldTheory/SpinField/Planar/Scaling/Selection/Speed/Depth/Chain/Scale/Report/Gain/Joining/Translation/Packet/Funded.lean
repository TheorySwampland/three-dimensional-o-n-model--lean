module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Restriction
import Mathlib.Tactic.Positivity

/-! All observation-dependent data are attached to the same physical tilt. The logarithmic diameter and the launch costs are uniform for each support budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

def PaidAt (m : ℕ) (H : ℝ) (Z : Tilt A) (N p : ℕ) (s B c : ℝ) : Prop :=
  ∀ n : ℕ, 8*n ≤ N → ∀ M ⊆ Translation.window n, M.card ≤ p →
    ∀ a, (∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a)) →
    ∀ F : Test A, Reads M F → ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      ∃ (U : ℕ → Finset Site) (ω : ℕ → Finset Site → ℂ) (C : ℝ),
        Interior m N U ∧ Measured m H U N Z M (scaled B ρ a F) ω ρ C B c

def Funded (m : ℕ) (H : ℝ) (T : ℕ → Tilt A) (s : ℝ) :=
  ∀ p : ℕ, ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ c ≤ Real.log 2/4 ∧
    ∀ᶠ N : ℕ in atTop, PaidAt m H (T N) N p s B c

theorem Funded.nonzero [MeasurableSingletonClass A] (h : Funded m H T s)
    (g : Geometry m H r u δ) (hs : 0 < s) (ha : ∀ N, ∀ z ∈ ball (0:ℂ) s, Smooth (T N) z) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ ball (0:ℂ) s, (T N).partition z ≠ 0 := by
  obtain ⟨_,_,_,_,_,he⟩ := h 0
  have hf : Reads ∅ (fun _ : Site → A => (0:ℝ)) :=
    ⟨fun _ _ _ => rfl,fun _ => le_rfl,fun _ => zero_le_one⟩
  filter_upwards [he] with N hN z hz
  obtain ⟨_,_,_,_,hd⟩ := hN 0 (by omega) ∅ (empty_subset _) le_rfl 0
    ⟨0,empty_subset _⟩ _ hf s hs le_rfl
  exact ((hd.run g (le_refl N) (ha N)).tower z hz).nonzero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
