module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fixed.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Budget
import Mathlib.Tactic.Linarith

/-! The calibrated signed reader has a uniform leg estimate and a physical approximation on the same fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Chain.Scale.Report.Gain
open Joining
open Joining.Packet.Signed.Restart (Bundle)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Survey (shell thickness)
open Contact (marks stationaryPoint)
open Meet.Mixing (mean)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

variable {A κ I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m g : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {F : Frame κ} {b : Book κ} {l : Filter I}
    {P : I → FieldLaw 2} {δ : I → ℝ} {H : I → Reference.Source}
    {q : I → Letters (A × Tag.Bits)} {k : I → Critical.Interaction.Kernel 2}
    {A₀ : Seminorm ℝ (SpinTest 2)} {Q : FieldLaw 2} {D : ℝ}
    {U : Reader (A × Tag.Bits)} {W : I → Reader (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {α : Group3 →* Equiv.Perm A}
    {z u h τ ε : ℝ}

variable {ψ : RealTest} {p σ L lo hi a t η r D₀ : ℝ}

open Recovery.Layer.Match

variable {N : ℕ} {v : ℝ}

set_option maxHeartbeats 2200000 in
theorem measured_squares (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hψ : Pack.Probe Q ψ)
    (hL : 0 < L) (hl : 0 < lo) (hh : 0 < hi)
    (hp : p ≤ 1) (hσ : 0 < σ)
    (ht : 4 ≤ t) (hη : 0 < η) (h₀ : 0 < r) (h₁ : t^2 * r < 1) :
    ∃ R ≥ (0:ℝ), ∃ E > (0:ℝ), ∃ B ≥ (0:ℝ),
      ∀ {μ : FieldLaw 2} {d D₀ : ℝ} {W : Reader (A × Tag.Bits)}
        {k : Critical.Interaction.Kernel 2} {G : Reference.Source}
        {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {α : Group3 →* Equiv.Perm A}
        {a τ z u h v : ℝ} {m N : ℕ} {K : Channel (width m) (A × Tag.Bits)}
        {U : Reader (A × Tag.Bits)} {q : Letters (A × Tag.Bits)},
      τ ≤ a → β = bits α → Reference.Generates G μ →
      Bundle μ d K q β U W z u h τ → Restores μ (fun n => fine d n W) →
      0 < v → (∃ C > (0:ℝ), Passage.Collar q N v C) →
      Spherical.Data μ k d ∧ Critical.Interaction.UnitTwoPoint k d ∧ Spherical.Smooth k →
      0 < d ∧ d + σ ≤ p ∧ SiteData.Supports μ d ψ U α a lo hi p L →
      Product.Paid q t η r D₀ → Product.Markov μ ∧ Product.Squares μ W d t D₀ B ∧
        ∃ ℓ > (0:ℝ), 2/ℓ ≤ E ∧ SiteData.Close μ W d ψ ℓ σ R := by
  obtain ⟨R,hR,M,_,E,hE,hu⟩ := SiteData.uniform_budget (A := A) hψ hp hσ hL hl hh
  obtain ⟨B,hB,hsq⟩ := Product.paid_second (A := A) M ht hη h₀ h₁
  refine ⟨R,hR,E,hE,B,hB,?_⟩
  intro μ d D₀ W k G β α a τ z u h v m N K U q ha he hg hb hr hv hcol hd hs hsp
  have hw := hb.fixed.actual
  have hm := Passage.field_moments hg
  obtain ⟨_,_,hc⟩ := hcol
  have hmark := markov_of_collar hv hc hb hr hm
  have heq := hb.fixed.equivariant
  rw [he] at heq
  have hgap := hs.2.2.weaken ha W z hw.narrow hw.inside heq hb.fixed.near
  obtain ⟨ℓ,hℓ,hℓ',hclose,hbudget⟩ := hu hd.1 hg hd.2.1 hs.1 hs.2.1 hgap
  exact ⟨hmark,hsq hb.conformal hw.draw hr hm (hw.inside.tight hw.narrow.le)
    (by linarith only [hp,hσ,hs.2.1]) hmark hsp hbudget,ℓ,hℓ,hℓ',hclose⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
