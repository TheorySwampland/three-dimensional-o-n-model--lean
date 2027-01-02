module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Resolution

/-! Choose any sufficiently large terminal mesh and pay its common nonnegative price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Registration
open Pressure.Convolution.Raw (Priced)
open Footprint (SeedPair)
open Mixed.Magnetic (mark width)

variable {U K ε C : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)

variable {M : Model t.frame} {s : Spacing}

def PricedAt (μ : Wide) (C : ℝ) (M : Model t.frame) (n : ℕ) (B : ℝ) :=
  ∀ (b : Grade.Raw t.gain t.book μ C (bound X) Δ) {I : Type}
    (v : I → Atlas.Space) (w : Finset I), Priced b M v (1/(n:ℝ)) w B

theorem Registered.terminal (h : Registered t c μ C U K ε M s) {k : ℕ}
    (hK : K = t.frame.period^k) :
    ∀ᶠ i : ℕ in atTop, Patch.Mesh M K (β^i) ∧ M.radius ≤ ((β^i:ℕ):ℝ) ∧
      ∃ B ≥ (0:ℝ), PricedAt t (X := X) μ C M (β^i) B := by
  have ht := Coupling.Tower.terminal M t.period k
  rw [← hK] at ht
  filter_upwards [ht] with i hi
  have hn : (1:ℝ) ≤ ((β^i:ℕ):ℝ) := by exact_mod_cast hi.1.pos
  have hp : 0 < ((β^i:ℕ):ℝ) := zero_lt_one.trans_le hn
  obtain ⟨B,hB⟩ := h.priced _ (one_div_pos.mpr hp) ((div_le_iff₀ hp).mpr
    (by rw [one_mul]; exact hn)) hi.1.radius
  refine ⟨hi.1,hi.2,max 0 B,le_max_left ..,fun b _ v w => ⟨le_max_left ..,?_⟩⟩
  intro g hg
  exact ((hB b v w).2 g hg).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (M.price_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
