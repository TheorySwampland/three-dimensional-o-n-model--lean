module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Hypothesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Absorb
import Mathlib.Tactic.Linarith

/-! The actual consecutive sensors supply a fixed clipping bound at every retained depth. Read each word as the lower letter of the preceding pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Meet.Mixing (mean)
open Meet.Weight (start)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

omit [DecidableEq κ] in
theorem overflow (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e freq τ) (hζ : 0 < ζ)
    (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hs : Sensors ν ψ e freq τ hc (bits β) q l N) (P : ℕ → ℝ) :
    ∃ H ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ D ≥ (1:ℝ),
      Contact.Overflow K Y mark q l F b P N α D H c := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq hr.width_eq)
  obtain ⟨L₀,_,H,hH,c,hc₀,hp⟩ := TreeJet.Overflow.window hν hc hm hr.index hf
  obtain ⟨C,hC,hq⟩ := hr.depth hc
  obtain ⟨D,hD,hd⟩ := Contact.enlarge (F := F) (hp.and (eventually_ge_atTop 1)) hC
  refine ⟨H,hH,c,hc₀,D,hC.trans hD,?_⟩
  filter_upwards [hs L₀] with s h t _ j hj w hw
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  obtain ⟨hv,hj'⟩ := hd t j hl
  obtain ⟨L,hL,W,_,_,_,hW⟩ := h (j-1) (by omega)
  have hp' := (hq t j ((Layer.later (F.size_nonneg t) hD).trans hl)).2.1 w hw
  have he := hv W hL hW.admissible hp' ζ hζ
  rw [hW.draw,Nat.sub_add_cancel hj'] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window
end
