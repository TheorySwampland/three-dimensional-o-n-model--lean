module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Forcing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.System

/-! Assemble the signed exterior source before Laurent inversion. The matrix and the density are evaluated at the same narrowed table and are composed with the same measured input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Time (Margin extent)
open Flow.Room (Ample)
open QFTInfra.Foundation (Point)
open Real (exp log)
open scoped Topology Classical

set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {δ θ : ℝ} {α u : Wide}

variable (a : Ample F N F.bound) (hf : Flow.Fit F)
    (h : Margin F δ) (s : F.Solvable ι N r o V)
local notation "D₁" => Time.density s h.unit h.arm
local notation "τ₀" => Time.discount F δ

open Resolve Meet Selection.Path Selection.Path.Series Move
open Meet.Resolvent (Sequence)
open scoped _root_.Ring

variable {s} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ η : ℝ} {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X (Table.Map F.Tone)} {R₀ : Family ℕ X (X →L[ℝ] Fin r → ℝ)}
    {Y : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled))}
    {B : Family ℕ X ((X →L[ℝ] Fin r → ℝ) →L[ℝ] Both (X →L[ℝ] Table.Map Hulled))}
    {A Z : Family ℕ X (Table.Map (ℤ × κ × κ))}
    {W : Table.Map F.Tone → Table.Map (ℤ × κ × κ)}
local notation "base₀" => F.slice o α.width
local notation "place₀" => F.put o α.width

def column (α : Wide) (η γ : ℝ) (A : Family ℕ X (Table.Map (ℤ × κ × κ)))
    (Y : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled))) :=
  merged (couple X (upperMap a hf h α)) (direct X η γ (lowerMap a hf h α)) A Y

theorem frozen (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (data : s.PeriodData) (hα : α.val ≤ u.val) (ht : θ ∈ Set.Ioo (Time.discount F δ) 1)
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hi : η ∈ Set.Ioo (0:ℝ) γ)
    (he : ∀ z t, row _ t (W z) = weight (η/γ) t • s.twin.sampled α (place₀ z)) :
    ∀ᶠ z in 𝓝 base₀, (couple X (upperMap a hf h α) (W z) +
      direct X η γ (lowerMap a hf h α)).comp
        (contour X s α u γ (Term.value h s α u θ) z) =
          contour X s α u η (source h s α u θ) z := by
  have hη : η ∈ Set.Ioo (0:ℝ) 1 := ⟨hi.1,hi.2.trans hγ.2⟩
  have hm : Tendsto (fun z => 1+Boundary.phase s α u (place₀ z)) (𝓝 base₀) (𝓝 1) := by
    have hz := (Boundary.phase_analytic s hα).continuousAt.tendsto
    rw [Boundary.phase_zero data hα] at hz
    simpa only [Function.comp_apply,add_zero] using (tendsto_const_nhds (x := 1)).add
      (hz.comp (Flow.Slot.put_limit o α))
  filter_upwards [(Flow.Slot.put_limit o α).eventually (values a hf h data hα ht),
    hm.eventually (Resolve.valid (X := X) hγ),hm.eventually (Resolve.valid (X := X) hη)]
    with z hz h₁ h₂
  unfold contour
  dsimp only
  rw [← hz]
  exact orbit_pair hγ hi h₁.1 h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2 _ _ _ _ (he z) _

theorem forcing (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (ho : Tendsto (fun i => origin (q i)) l (𝓝 base₀))
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hi : η ∈ Set.Ioo (0:ℝ) γ)
    (ha : BoundedCoeff l A) (hz : Evaluates l w q W Z) (hm : Modulo l w v A Z)
    (he : ∀ z t, row _ t (W z) = weight (η/γ) t • s.twin.sampled α (place₀ z))
    (hb : Evaluates l w q (contour X s α u γ (Term.value h s α u θ)) B)
    (hy : BoundedCoeff l Y) (hr : BoundedCoeff l R₀)
    (hn : Modulo l w v Y (Series.apply B R₀)) :
    Recovery.Forcing l w v q h s α u θ η R₀ (column a hf h α η γ A Y) := by
  have hθ : θ ∈ Set.Ioo (0:ℝ) 1 := ⟨h.unit.1.trans ht.1,ht.2⟩
  have hη : η ∈ Set.Ioo (0:ℝ) 1 := ⟨hi.1,hi.2.trans hγ.2⟩
  have hs : AnalyticAt ℝ (source h s α u θ) o :=
    (impulse_analytic h data hα hθ).add (absence_analytic h data hα hθ)
  obtain ⟨U,hU⟩ := contour_analytic X data hα hη hs
  have hc := Evaluates.field hU hq ho hw.zero
  exact ⟨merge_bound _ _ ha hy,_,hc,projection hw hq ho _ _ hz hb hc hy hr hm hn
    (frozen a hf h X data hα ht hγ hi he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
