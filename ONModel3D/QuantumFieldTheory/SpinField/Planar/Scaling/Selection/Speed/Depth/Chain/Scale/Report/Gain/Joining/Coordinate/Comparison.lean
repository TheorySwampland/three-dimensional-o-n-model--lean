module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Center
import Mathlib.Tactic.Positivity

/-! The initial shift on every normalized panel is the center shift.
The comparison theorem then reads the actual finite prediction maps
and replaces that initial shift on the nearby laws. -/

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

open Joining.Lifting.Change (Chart Rate)

variable [Nonempty A] [FiniteDimensional ℝ F]
    {w : Panel β F N} {D : F ≃ₗ[ℝ] F}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {J : F ≃ₗ[ℝ] G}
    {B κ c₀ C₀ : ℝ}

local notation "f₀" => w.frame x (M N) D
local notation "f₁" => fun i => w.frame (y i) (R i N) D

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
theorem Center.compare [l.NeBot] (h : Center x M w D J B)
    (hp : Words l p q) (hv : Varies l M R)
    (hκ : 0 < κ) (hl : ∀ i, Lower (p i) κ)
    (hk : 2 ≤ k) (hC : 0 < C) (hd : 0 < d)
    (h₀ : LocalBound x M k a d C) (h₁ : ∀ i, LocalBound (y i) (R i) k a d C)
    (hs : ∀ z, Follows l p q (fun i => (f₁ i).seed z) ((f₀).seed z))
    (hr : w.Right x (M N) H) (hi : ∀ i, w.Right (y i) (R i N) H)
    (hg : ∀ j ≥ (2:ℕ), ∃ c > (0:ℝ), ∃ P > (0:ℝ), ∃ e ≥ (0:ℝ),
      (f₀).Crude (4*j) c P e ∧ ∀ i, (f₁ i).Crude (4*j) c P e) :
    ∃ r > (0:ℝ), ∃ S > (0:ℝ), ∀ᶠ i in l, ∀ b : Base β L (p i),
      Nonempty (Spectrum.Band b k (a+a) r S) := by
  have hall : AllOrders f₀ := by
    intro j hj
    obtain ⟨c,hc,P,hP,e,he,hu,_⟩ := hg j hj
    exact ⟨c,hc,P,hP,e,he,hu⟩
  obtain ⟨c,hc,P,hP,e,he,hu,hu'⟩ := hg k hk
  have hB := hC.trans_le (le_max_left C P)
  let a₀ := h₀.mono le_rfl le_rfl (le_max_left C P) hB.le
  let a₁ (i : I) := (h₁ i).mono le_rfl le_rfl (le_max_left C P) hB.le
  let u := a₀.input w D hr hB.le (Lifting.Frame.increase (le_max_right C P) hu)
  let v (i : I) := (a₁ i).input w D (hi i) hB.le (Lifting.Frame.increase (le_max_right C P) (hu' i))
  obtain ⟨ht,hz,hD⟩ := h.detect u.coordinate rfl hB.le hall
  exact Lifting.Frame.nearby hp hk hc hB hd he hκ hl u v ht hz h.chart hD
    (hv.coordinates rfl (fun _ => rfl)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
