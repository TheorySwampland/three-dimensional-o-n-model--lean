module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Signal

/-! The common physical law restores every retained atom and every calibration pair on the same ordered survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (Tree domain)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent iterate)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (drawn)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)

local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "Tip" => Meet.Terminal.rule («K» := K) H


open Meet.Weight (threshold actual start)
variable {κ : Type} {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {a G B : ℕ} {ζ η α : ℝ} {R₀ : Spacing}

open Magnetic.Word.Contact (Words marks Realization Restoring)
open Magnetic.Word.Geometry (scene Ready)
open Finset Real
open Survey (panel shell thickness)
open Meet.Mixing (mean)

local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

variable [Nonempty A] [Fintype κ]

set_option maxHeartbeats 1350000 in
theorem measured (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hs : Setup hν η) (hη : ε ≤ η)
    (hm : F.period = (width m:ℝ)) (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ) (s : ℕ)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < (B:ℝ)) (hF : F.ratio.val = (B:ℝ))
    (hR : R₀.val ≤ 1) (hRA : 2 ≤ R₀.val * F.protect) (hb : b.hi < R₀.val)
    (hτ : b.unit.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∃ U₁ ≥ (1:ℝ), ∃ V ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∀ᶠ n in l, ∀ y : F.Tone, F.size y ≤ Meet.Weight.threshold w N n →
    ∀ j ∈ Icc (Meet.Weight.start C (F.size y)) (actual w N n), ∀ v : Words y, Ready α y j v →
      let X := panel K (Y j) mark (marks b y j v)
      let law := mean (U (Depth.move (-(j:ℤ)) (n+s))) X.sites
      X.Positive law ∧ X.Restores law (Short.raw hν b.unit R₀ (time₀ (n+s)) B (scene y) v)
        j U₁ V c := by
  have hwidth : 1 < (width m:ℝ) := F.period_gt.trans_eq hm
  have hm' : 1 < width m := by exact_mod_cast hwidth
  have hm₀ : 0 < m := by unfold width at hm'; omega
  obtain ⟨d₀,_,U₁,hU,V,hV,c,hc,hpass⟩ := hs H hm' hG hf
  have hgeo := accurate (ε := α) hw hN hl (log_pos hwidth) (log (width L))
    s hA hB hF hR hRA hb
  obtain ⟨C,hC,hparcel⟩ := Contact.parcels F hm H hτ hα (by omega : 0 < G) hGα 0
  obtain ⟨C',hC',hj⟩ := Contact.enlarge (F := F)
    (hpass.and (eventually_ge_atTop (s+1))) hC
  refine ⟨C',hC.trans hC',U₁,hU,V,hV,c,hc,?_⟩
  filter_upwards [supply L u hm₀ hw hN hl hP hη d₀,hgeo]
    with n hn hv y hy j hj' v hready
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj'
  have h₁ := hparcel y j ((Layer.later (F.size_nonneg y) hC').trans hlo) v hready
  obtain ⟨h₂,h₃⟩ := hj y j hlo
  obtain ⟨h₄,h₅,h₆,h₇,h₈⟩ := hn j hhi s (by omega)
  obtain ⟨δ₀,hδ₀,h₉,h₁₀⟩ := hv y hy j (by omega) hhi v hready
  have he := visit_mesh hm L (Depth.move (-(j:ℤ)) (n+s)) j
  rw [h₄] at he
  rw [← h₆]
  exact h₂ _ h₅ h₇ h₈ b y v hτ hready hF he h₁₀ h₉ hδ₀ h₁ hζ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
