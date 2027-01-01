module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Bound

/-! Combine the two orders and the cost of the reading at one price.
The resulting coordinates are still exactly the original local readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Contact (Words Follows)
open Spectrum (Base Admitted)
open Joining.Lifting (Frame)
open scoped Classical Topology Ring

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N k a : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C H c d e : ℝ}
    {I : Type} {l : Filter I} {p : I → Letters A} {y : ∀ i, Base β L (p i)}
    {M : ℕ → Hilbert q →ₗ[ℝ] F} {R : ∀ i, ℕ → Hilbert (p i) →ₗ[ℝ] F}

open Carrier.Tier (Slim)
open Carrier.Balance (FixedOn NormLE slim_lower)
open Real (exp log)

variable [Nonempty A]
    {a₂ a₁ j : ℕ} {d₂ d₁ C₂ C₁ B r : ℝ}

theorem Damps.mono (h : Damps x M k a d C) (hj : a ≤ j) (hr : r ≤ d) (hB : C ≤ B) :
    Damps x M k j r B :=
  fun u hu hv hi hb => h u hu (hv.trans hr) (hj.trans hi) (hB.trans hb)

structure LocalBound (x : Base β L q) (M : ℕ → Hilbert q →ₗ[ℝ] F)
    (k a : ℕ) (d C : ℝ) : Prop where
  read : ReadBound x M a C
  two : Damps x M 2 a d C
  high : Damps x M k a d C

theorem localBound (hr : ReadBound x M a C)
    (ht : Damps x M 2 a₂ d₂ C₂) (hk : Damps x M k a₁ d₁ C₁) (hC : 0 ≤ C) :
    LocalBound x M k (max a (max a₂ a₁)) (min d₂ d₁) (max C (max C₂ C₁)) :=
  ⟨hr.mono (le_max_left _ _) (le_max_left _ _) (hC.trans (le_max_left _ _)),
    ht.mono (le_max_of_le_right (le_max_left _ _)) (min_le_left _ _)
      (le_max_of_le_right (le_max_left _ _)),
    hk.mono (le_max_of_le_right (le_max_right _ _)) (min_le_right _ _)
      (le_max_of_le_right (le_max_right _ _))⟩

theorem LocalBound.mono (h : LocalBound x M k a d C)
    (hj : a ≤ j) (hr : r ≤ d) (hB : C ≤ B) (hb : 0 ≤ B) :
    LocalBound x M k j r B :=
  ⟨h.read.mono hj hB hb,Damps.mono h.two hj hr hB,Damps.mono h.high hj hr hB⟩

variable [FiniteDimensional ℝ F] (w : Panel β F N) (D : F ≃ₗ[ℝ] F)

def LocalBound.input (h : LocalBound x M k a d C)
    (hr : w.Right x (M N) H) (hC : 0 ≤ C)
    (hv : (w.frame x (M N) D).Crude (4*k) c C e) :
    (w.frame x (M N) D).Input k a N c C d e where
  coordinate := h.read.coordinates w D hr
  crude := hv
  high_two := h.two _ rfl le_rfl le_rfl le_rfl hC
  high := h.high _ rfl le_rfl le_rfl le_rfl hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
