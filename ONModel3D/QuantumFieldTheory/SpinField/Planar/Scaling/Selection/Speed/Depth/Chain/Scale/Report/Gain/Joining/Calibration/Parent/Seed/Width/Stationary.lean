module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total

/-! The repriced branch retains the lower bound on its magnetic scalar and
the exact vacuum and color identities. Its high-width letters are kept for the initial trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Finset Filter Network Network.Flow
open Slot (Mass)
open Network.Eliminate (low)
open Recovery.Letter
open Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice)
open Report (Step colors vacuum)
open Symmetry.Spatial (Strong Rotates fixed_along)
open Initial.Orbit (project)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {η θ : Wide}
    {u d Δ p σ ε H : ℝ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} [FiniteDimensional ℝ (low Q Δ p)]
    (X : High.Supply κ Q Δ p d u η)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)

local notation "Λ" => (A × Tag.Bits)
local notation "Y" => X.atWidth θ hθ
local notation "R" => reprice (F := X.F) (le_refl u) hw
local notation "w" => X.F.widen η.val θ.val

variable {Θ : Type} [Fintype Θ] {m : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {S : Step X.F u Δ σ m (A × Tag.Bits) Θ}
    {Z : A × Tag.Bits → Mass X.F u}
    {U : Table.Map X.F.Tone → A × Tag.Bits → Mass X.F u}

set_option maxHeartbeats 1000000 in
theorem stationary (sp : Spectrum Q Δ) (g : High.Supply.Gap σ Q Δ d) (k : ℕ)
    (ho : S.op = (Y).replacement g sp k) (he : S.η = θ)
    (hU : S.Branch (project (bits ρ)) Z U) (hH : ‖U (Y).base‖ ≤ H)
    (hε : ε ≤ |((Y).replacement g sp k).scalar Tag.mark (Y).base (U (Y).base)|) :
    let V := fun x => R ∘ U (w x)
    ‖V X.base‖ ≤ H ∧
    ε ≤ |(X.replacement g sp k).scalar Tag.mark X.base (V X.base)| ∧
    ContinuousAt V X.base ∧
    ∀ᶠ x in 𝓝 X.base, (∑ a, V x a = vacuum X.F u η) ∧
      Mark.Orbit.project (colors Tag.mark (V x)) = colors Tag.mark (V x) := by
  intro V
  have hb : w X.base = (Y).base := X.F.slice_widen X.stable η θ hw
  have hs : w X.base = S.op.base := by rw [ho]; exact hb
  have ht : Tendsto w (𝓝 X.base) (𝓝 S.op.base) := hs ▸ (w).continuous.tendsto _
  refine ⟨(bound hw).trans (by rw [hb]; exact hH),?_,?_,?_⟩
  · unfold V
    rw [scalar X hw hθ g sp k,hb]
    exact hε
  · change Tendsto V (𝓝 X.base) (𝓝 (V X.base))
    apply tendsto_pi_nhds.mpr
    intro i
    have hf := tendsto_pi_nhds.mp (hU.1.continuousAt.tendsto.comp ht) i
    unfold V
    rw [hs]
    exact (R).continuous.continuousAt.tendsto.comp hf
  filter_upwards [ht.eventually (Stationary.total hU)] with x hx
  refine ⟨total hw (he ▸ hx.1),?_⟩
  rw [← Initial.Orbit.colors_project ρ,show project (bits ρ) (V x) = V x from projected hw hx.2]

set_option maxHeartbeats 1000000 in
theorem covariance (sp : Spectrum Q Δ) (g : High.Supply.Gap σ Q Δ d) (k : ℕ)
    (ho : S.op = (Y).replacement g sp k) (he : S.η = θ)
    (hm : S.mark = Tag.mark) (hr : Rotates (bits ρ) S.weights)
    (a : ℝ) (hU : S.Branch (project (bits ρ)) Z U)
    (hZ : Stationary.Stable S (project (bits ρ)) Z
      (Letter.Period.Magnetic.Recovery.Local.Start.initial (Y).h X.c a Δ) U) :
    ∀ᶠ x in 𝓝 X.base, Turn.Compresses θ ((Y).replacement g sp k) (w x) →
      Strong (bits ρ) θ (U (w x)) ∧ Strong (bits ρ) η (R ∘ U (w x)) := by
  have hf := fixed_along (Y).h X.c a he hU hZ hr hm X.o (by rw [ho]; rfl)
  rw [ho] at hf
  have ht : Tendsto w (𝓝 X.base) (𝓝 ((Y).replacement g sp k).base) := by
    rw [← show w X.base = ((Y).replacement g sp k).base from X.F.slice_widen X.stable η θ hw]
    exact (w).continuous.tendsto _
  filter_upwards [ht.eventually hf] with x hx hcomp
  exact ⟨hx hcomp,strong hw (hx hcomp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
