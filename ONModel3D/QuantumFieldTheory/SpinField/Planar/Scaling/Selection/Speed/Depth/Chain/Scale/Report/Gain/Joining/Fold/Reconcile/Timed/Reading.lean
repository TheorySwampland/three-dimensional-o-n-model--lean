module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Ladder.Contact

/-! Read an actual unweighted endpoint product in its normalized chart. Every leg comes from the terminal readings of the same physical system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed

open Critical Filter Finset Network Reference Real WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words code fill)
open Magnetic.Word.Geometry (Ready Margin)
open Rebase (price probeAt)
open Magnetic.Word.Layer (chart load)
open Meet.Weight (actual threshold)
open scoped Classical

variable {X κ A : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] [DecidableEq κ]
    {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {m k s j s' l : ℕ} {g : Filter ℕ} {N : ℕ → ℕ} {Z w J : ℕ → ℝ}
    {ε β C D K c H C₀ η μ σ δ : ℝ}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {T : FormalMultilinearSeries ℝ X X}

local notation "P" => Endpoint.length F + Endpoint.length F

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (Baseline table StableLaw)
open Relay.Layout (Readout domain)

variable [Nonempty A] {B m₁ n i : ℕ} {K₀ : Channel (width m) A} {R₀ ρ r₀ : Spacing}
    {h : Relay.Layout.Context K₀ m₁ j B n 0 R₀ ρ F b ε r₀}
    {f : ℕ → Readout A Direction m m₁ j ρ} {v₀ : ℕ → Readout A ℝ m m₁ j ρ}
    {x : X} {E : ℝ} {hb : Baseline U s (-(j:ℤ))}

local notation "Q₀" => table hb (domain m j) x

def Reading (h : Relay.Layout.Context K₀ m₁ j B n 0 R₀ ρ F b ε r₀)
    (Q : TreeJet.Model (↥(domain m j) → A)) (f : ℕ → Readout A Direction m m₁ j ρ)
    (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) (k : ℕ) : Prop :=
  (∀ i ≤ n, (B:ℝ)^i*r₀.val ≤ (width m:ℝ)^j) ∧ (P) ≤ j ∧
    ∃ H ≥ (0:ℝ), ∃ A₂ : ℝ, ∃ σ ∈ Set.Ioc (0:ℝ) 1, ∃ δ ∈ Set.Icc (0:ℝ) 1,
    ∃ D ≥ TreeJet.Layout.budget m m₁,
      Terminal.Measured h Q f lab U s x k H A₂ ∧ Bundle.Permits (P) j H 1 A₂ ∧
      StableLaw K₀ D j k (Arm.test σ k j) δ (exp (-A₂*j)) Q

set_option maxHeartbeats 2200000 in
theorem reading (hf : Network.Flow.Fit F) (he : F.ends = b.ends)
    (hm : Reading h Q₀ f lab U s x k) (hx : ‖x‖ ≤ 1)
    (hr : ∀ y z, List.Perm y z → p s' l y = p s' l z)
    (hv : Visit m k lab U p b ε β V s' l j t T E)
    (ht : Substitution.Common U s j s' l k T) (hj : j ≤ 2*l)
    {a : Spacing} (ha : Signal.step F l * Relay.Layout.level F.ratio r₀ i = a)
    (v₀ : ℕ → Readout A ℝ m m₁ j ρ) {h₀ : ℕ} (hi : i+h₀ ≤ n) (y z : Fin F.ends.count)
    (hy : t.val.val = Network.Flow.Slot.shrinkBy a (F.bridge y z h₀)) :
    ∀ q ≤ k, |coeff q (Ladder.raw h Q₀ f v₀ i h₀ y z) -
      load F β t * (V s').comp T q (fun _ => x) t| ≤ E := by
  obtain ⟨h₁,h₂,H,hH,A₂,σ,hσ,δ,hδ,D,hD,hm',hb',hs⟩ := hm
  obtain ⟨δ',_,hc,hw⟩ := hv
  have hu := hw x hx (Dynamic.physical b
    (Ladder.reader h Q₀ f (Signal.step F l) (Substitution.remaining p s' l t T x)) t)
  have hz := hu (fun u hready =>
    Substitution.word hc ht (add_nonneg (exp_pos _).le (exp_pos _).le) hm' h₁ hj hx
      h₂ hD hH hσ.1 hσ.2 hδ.1 hδ.2 hb' hs hr hready)
  rw [Ladder.contact h Q₀ f v₀ hf he hi ha _ y z hy] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed
end
