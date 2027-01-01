module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Reflected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Entry

/-! Use the bounded compact-record payoff in the microscopic row
limit. Its charged expectation agrees with the paired pressure
computation by equality of the two reflection marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

open UniqueCFT.Report (Law)
open Joining.Experiment (Sample)
open Joining.Experiment.Reading (Follow weighted exterior_test exact_outer)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] [Nonempty A]
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {B : Reference.Sensor (Field 2) (Word A m)}
    {hν : IsFreeBoundaryState betaChi ν} {j₀ : ℕ → ℕ}
    {Z : Finset Site} {r : ℕ}
    {w : ↥Z → Word A m → ℝ}

open Joining.Experiment (Pixels Profile)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {τ δ H₀ κ η : ℝ} {n : ℕ} {T : ℕ → Tilt (Word A m)}
    {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {r₀ : Carrier.Tier.Route A (Word A m)}
    (p : ℕ × ℕ → Pixels A) (σ₀ : Ω) (h : ∀ n, (T n).Disk δ H₀) (ht : |τ| < δ)
    (K : ℕ × ℕ → ℕ → Site → Word A m → Law A)
    (y : ∀ i, Profile ν r₀ κ η (D i))


open Carrier Reference
open Reflect.Readout (expect)
variable {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {J : Word A m → Law V} {b : V → A} {G₀ : Balance.Book (Word A m) V}
    (t : Balance.Track A r₀ J b G₀)

open Translation.Placement (install Outer margin)
open Recovery.Layer.Match
open Inversion (cap)
variable {W : Reader (Word A m)} {C : ℝ} {η₀ : RealTest} {c : Spacing}
    {K₀ : ℕ}

set_option maxHeartbeats 1000000 in
include h ht in
omit [MeasurableSingletonClass A] [Nonempty A] in
theorem insert (hΔ : Stress.ConformalLaw Q Δ) (hP : Sphere.Positive Q Δ)
    (hk : 2 ≤ K₀) (hw : Meet.Restart.Tight W)
    (d : Outer (normalizedLaw Q) W n (s n) (T n).zone)
    (hm : 2*(width ((Square.size (m+R+1))):ℝ) + ‖v‖ ≤ margin n)
    (hr : Reflected Q Δ (T n) τ (install d) (s n) K₀ v R C) :
    ∃ hv : ∀ i ∈ box ((Square.erase K₀ (m+R+1))), v+i ∈ (((T n).zone ∪ box (s n))),
    ∃ g : (Probe → ℝ) → ℝ, Measurable g ∧
      (∀ x, g x ∈ Set.Icc (0:ℝ) (cap (((T n).zone ∪ box (s n))))) ∧
      (∀ ω, weighted (install d) (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) 1 (shrink Δ m ω) =
        g (Reflection.read (reflectedAt Δ) (center Δ m ((Square.size (m+R+1))) v ω))) ∧
      Nonempty (Pairing ((T n).partition τ).re (common g (normalizedLaw Q) Δ) C R) := by
  obtain ⟨hv,f,hf,he,h₁⟩ := hr
  obtain ⟨g,hg,hb,he'⟩ := Inversion.payoff Δ hw d hm (removable hk _) hv
    (w := (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re)))) (fun z x => (h n).half ht z.val x)
  have heq := Inversion.canonical (Sphere.positive_map hP _) hΔ hf hg
    (m := m) (R := ((Square.size (m+R+1)))) (v := v) (fun ω => (he ω).symm.trans (he' ω))
  exact ⟨hv,g,hg,hb,he',heq ▸ h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
