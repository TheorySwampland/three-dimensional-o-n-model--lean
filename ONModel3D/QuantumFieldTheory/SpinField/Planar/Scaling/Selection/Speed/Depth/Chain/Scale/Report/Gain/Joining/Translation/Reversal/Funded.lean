module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Scale

/-! Hold the reverse input fixed before selecting a comparison depth, varying only the allowed terminal estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (grid seedRegister firstRegister remaining)
open Attach (starts)
open Reflect.Readout (Reads)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Tilt A} {F : Test A} {g f : Finset Site → ℂ}

open Translation.Packet (capacity)
variable {κ C : ℝ} {G L : ℂ → Finset Site → ℂ}

variable {cost : Finset Site → ℝ}
    {h : Program m H U N Z M F G L w s κ C B c}

variable {T : ℕ → Tilt A} {K η ρ : ℝ} {a i : ℕ}

structure Family (A : Type) where
  bare : ℕ → ℂ → Finset Site → ℂ
  marked : ℕ → Finset Site → Test A → ℂ → Finset Site → ℂ

variable {x : Family A}

def PaidAt (m : ℕ) (H : ℝ) (x : Family A) (Z : Tilt A) (N p : ℕ) (s B c : ℝ) :=
  ∀ n : ℕ, 8*n ≤ N → ∀ M ⊆ Translation.window n, M.card ≤ p →
    ∀ a, (∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a)) →
    ∀ F : Test A, Reads M F → ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      ∃ (U : ℕ → Finset Site) (w : ℕ → Finset Site → ℂ) (κ C : ℝ),
        Packet.Interior m N U ∧
        Program m H U N Z M (Packet.scaled B ρ a F)
          (x.bare N) (x.marked N M (Packet.scaled B ρ a F)) w ρ κ C B c

def Funded (m : ℕ) (H : ℝ) (x : Family A) (T : ℕ → Tilt A) (s : ℝ) :=
  ∀ p : ℕ, ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ c ≤ Real.log 2/4 ∧
    ∀ᶠ N : ℕ in atTop, PaidAt m H x (T N) N p s B c

omit [MeasurableSingletonClass A] in
theorem Funded.nonzero (h : Funded m H x T s) (geo : Geometry m H r u δ)
    (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ ball (0:ℂ) s, (T N).partition z ≠ 0 := by
  obtain ⟨_,_,_,hc,_,he⟩ := h 0
  have hf : Reads ∅ (fun _ : Site → A => (0:ℝ)) :=
    ⟨fun _ _ _ => rfl,fun _ => le_rfl,fun _ => zero_le_one⟩
  filter_upwards [he] with N hN z hz
  obtain ⟨_,_,_,_,_,hd⟩ := hN 0 (by omega) ∅ (empty_subset _) le_rfl 0
    ⟨0,empty_subset _⟩ _ hf s hs le_rfl
  exact hd.nonzero geo hc.le hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
