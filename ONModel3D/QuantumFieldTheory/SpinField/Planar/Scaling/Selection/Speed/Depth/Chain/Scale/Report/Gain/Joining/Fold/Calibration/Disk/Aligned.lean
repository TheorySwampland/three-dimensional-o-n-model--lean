module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Scale

/-! Keep the interior estimate at observation scale while allowing deeper actual stops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev MarkedTable (A : Type) := ℕ → Finset Site → Test A → ℂ → Finset Site → ℂ

variable {T : ℕ → Tilt A} {x : MarkedTable A}

def PaidAt (m : ℕ) (H : ℝ) (x : MarkedTable A) (Z : Tilt A)
    (N p : ℕ) (s B c : ℝ) :=
  ∀ n : ℕ, 8*n ≤ N → ∀ M ⊆ Translation.window n, M.card ≤ p →
    ∀ a, (∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a)) →
    ∀ F : Test A, Reads M F → ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      ∃ (U : ℕ → Finset Site) (d : ℕ), N ≤ d ∧ Packet.Interior m N U ∧
        Measurement m H U d Z M (Packet.scaled B ρ a F)
          (x N M (Packet.scaled B ρ a F)) ρ B c

def Funded (m : ℕ) (H : ℝ) (x : MarkedTable A) (T : ℕ → Tilt A) (s : ℝ) :=
  ∀ p : ℕ, ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ c ≤ Real.log 2/4 ∧
    ∀ᶠ N : ℕ in atTop, PaidAt m H x (T N) N p s B c

def Aligned (m : ℕ) (x : MarkedTable A) :=
  ∀ p k : ℕ, ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∀ l ≥ N,
    ∀ n, 8*n ≤ N → ∀ M ⊆ Translation.window n, M.card ≤ p →
    ∀ F : Test A, Reads M F → ∀ X : Finset Site, X.card ≤ k →
    Packet.inside X (Packet.central m N 1) → ∀ i ≤ k,
      ‖coeff (fun t => x N M F t X) i - coeff (fun t => x l M F t X) i‖ ≤ C*exp (-d*N)

variable [MeasurableSingletonClass A]

theorem Funded.nonzero (h : Funded m H x T s) (geo : Geometry m H r u δ)
    (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ ball (0:ℂ) s, (T N).partition t ≠ 0 := by
  obtain ⟨_,_,_,hc,_,he⟩ := h 0
  have hf : Reads ∅ (fun _ : Site → A => (0:ℝ)) :=
    ⟨fun _ _ _ => rfl,fun _ => le_rfl,fun _ => zero_le_one⟩
  filter_upwards [he] with N hN t ht
  obtain ⟨_,_,_,_,hd⟩ := hN 0 (by omega) ∅ (empty_subset _) le_rfl 0
    ⟨0,empty_subset _⟩ _ hf s hs le_rfl
  by_cases h₀ : t = 0
  · rw [h₀,(T N).partition_zero]
    exact one_ne_zero
  exact (hd.read geo hs hc.le ht h₀).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
