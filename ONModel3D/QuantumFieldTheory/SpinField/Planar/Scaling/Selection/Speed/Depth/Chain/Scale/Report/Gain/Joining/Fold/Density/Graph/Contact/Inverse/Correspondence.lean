module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Column

/-! The complete unweighted row of the analytic sheet acts by precisely the grouped radial kernel. This comparison holds at every signed time and every input direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Critical Filter Network
open Network.Flow (Frame Wide Tuning Realization Channel radial Weight)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Classical InnerProductSpace Topology _root_.Ring

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables}
    {Q : FieldLaw 2} {Δ : ℝ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

local notation "K₀" => normalizedKernel Q
local notation "T₀" => radial K₀ Δ F.ratio.val
local notation "V₀" => Flow.reference K₀ Δ k F.protect F.ratio.val
local notation "X₀" => (κ ⊕ Fin 2) → ℝ
variable (a : Realization F N (normalizedKernel Q) Δ k f g D)
    (c : Flow.Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3))
    (s : F.Solvable ι N r o (Flow.reference (normalizedKernel Q) Δ k F.protect F.ratio.val))
    {e : (Fin 2 → ℝ) →L[ℝ] space Q Δ}

open Resolve
open Exterior (unweight)
open Stress.Fusion.Odd

variable {γ : ℝ} (u : Wide) (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < γ^F.long)
local notation "G₀" => Fin r → ℝ
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "U₀" => Both (X →L[ℝ] (κ ⊕ Fin 2) → ℝ)

include a c hγ hk

theorem corresponds
    (he : ∀ d, e (Pi.single d 1) = F.pointFactor N Δ • Magnet.state K₀ Δ d) :
    Exterior.Corresponds (offset F.long)
      (labeled (kernel (F.ratio.val^Δ • T₀) f g D e (normal N.normal))) γ
      (equation s u X γ o) := by
  intro Y n x
  let X₁ (i : ℤ) := unweight γ i Y x
  let Z (i : ℤ) := unweight γ i (equation s u X γ o Y) x
  let P (i : ℤ) := (pair (unweight γ i (template s u X γ o Y) x)).1
  let U (i : ℤ) := (pair (unweight γ i (colors s u X γ o Y) x)).1
  refine transfer (t := F.ratio.val^Δ • T₀) (a := f) (b := g) (d := D) (p := e)
    N.normal F.long X₁ Z (P := P) (U := U) ?_ ?_ (fun i => equation_at s u hγ hk o Y i x) n
  · intro i
    refine (template_sum s u hγ hk o Y i x).1.congr_fun fun j => ?_
    rw [ladder_point a c]
    rfl
  intro i
  refine (colors_sum s u hγ hk o Y i x).1.congr_fun fun j => ?_
  rw [anchor_base a s he]
  rfl

omit hγ hk in
theorem left [FiniteDimensional ℝ X] (z : Flow.Spectrum Q Δ) (hn : N.normal = Flow.Joint.Density.normal g) :
    ∀ᶠ γ in 𝓝[<] (1:ℝ),
      ∃ L : (U₀) →L[ℝ] U₀, L.comp (equation s u X γ o) = Exterior.sync := by
  obtain ⟨e,he,C,hC,γ₀,hγ₀,h⟩ := estimate a c z hn
  have ht : Tendsto (fun γ : ℝ => γ^F.long) (𝓝[<] 1) (𝓝 (1^F.long)) :=
    (continuousAt_id.pow F.long).tendsto.mono_left nhdsWithin_le_nhds
  rw [one_pow] at ht
  filter_upwards [ht.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)),
    (le_mem_nhds hγ₀.2).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with γ hK h₀ h₁
  have hγ : γ ∈ Set.Ioc (0:ℝ) 1 := ⟨hγ₀.1.trans_le h₀,le_of_lt h₁⟩
  exact Exterior.injective hC hγ.1 (h γ ⟨h₀,hγ.2⟩) _ (corresponds a c s u hγ hK he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
