module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Bound
import Mathlib.Tactic.Positivity

/-! For a fixed number of magnetic legs, return the complete original product on the requested cylinder. The threshold on graph size stays independent of the tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries Network
open Network.Flow.Mark (Book)
open Meet.Mixing (mean)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {K : Channel (width m) A} {mark : Fin 2 → A → ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
    {p : List Signal.Mark} {q : ℕ → ℤ → Letters A} {x : X}
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {ν : State} {β : Group3 →* Equiv.Perm A} {α C C₀ C₁ H M B γ ξ : ℝ}
local notation "Y₀" => shell m g (thickness 4 j)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "G₀" => Profile.test U s (-(j:ℤ))

variable [Nonempty A]

set_option maxHeartbeats 2400000 in
theorem Rates.plain (ht : Rates l N P F b K g mark q U α C H) (hH : 1 ≤ H)
    (h : Strip.Estimates l N K U) (hb : Survey.Broad l N U)
    (hbase : ∀ s i, Baseline U s i) (hc : ∀ s i, Consistent U s i)
    (he : ∀ s i S, Profile.base ∘ Profile.test U s i (S := S) = mean (q s i) S) :
    Plain l N U K (fun j => shell m g (thickness 4 j)) mark F b P α C := by
  intro k M₀ n
  let D := TreeJet.Layout.budget m 1
  obtain ⟨d,hd⟩ := ht.ready h hb D n k M₀ 1
  refine ⟨d,?_⟩
  filter_upwards [hd] with s hs t hsize j hj hd' x hx u hu p hl S hS
  obtain ⟨hp,hu'⟩ := hs t hsize j hj hd' x hx u hu
  let A₀ := Survey.sites K (shell m g (thickness 4 j)) p
  have hv : A₀ ⊆ box (Probe.size D j) := hp.1.sites
  obtain ⟨E,hE,hr⟩ := hu' (hbase s _) _ hv
  have h₀ : A₀ ⊆ A₀ := Subset.refl _
  refine (plain_read h₀ mark x (hbase s _) (hc s _) (he s _) hp hr le_rfl hv
    (zero_le_one.trans hH) hE.single hE.product hl S hS).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp.1.parcel.count)
    (by positivity : 0 ≤ (exp (E*j)^2)⁻¹)).trans hE.total

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
