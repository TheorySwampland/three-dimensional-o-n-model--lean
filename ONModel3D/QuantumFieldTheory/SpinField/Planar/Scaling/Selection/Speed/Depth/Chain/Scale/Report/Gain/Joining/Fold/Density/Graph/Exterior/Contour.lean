module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart

/-! Specialize the response to the original measured width of the common table. The same orbit constructor is used for the source and the unknown. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Network.Flow (Frame Wide Tuning Symbol Weight)
open scoped Classical Topology _root_.Ring

variable {ι κ D : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {α u : Wide} {δ θ γ : ℝ}

local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "Op" => ((κ ⊕ Fin 1) → ℝ) →L[ℝ] (κ ⊕ Fin 1) → ℝ
local notation "Hist" => Resolve.Both (D →L[ℝ] (κ ⊕ Fin 1) → ℝ)

set_option maxHeartbeats 2500000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : F.Solvable ι N r o V}
    {A : F.Tables → (Fin r → ℝ) →L[ℝ] E}

def contour (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : F.Solvable ι N r o V) (α u : Wide) (γ : ℝ)
    (A : F.Tables → (Fin r → ℝ) →L[ℝ] E) (z : Table.Map F.Tone) :
    (D →L[ℝ] Fin r → ℝ) →L[ℝ] Resolve.Both (D →L[ℝ] E) :=
  let T := F.put o α.width z
  orbit D γ (1+Boundary.phase s α u T) (A T)

theorem contour_analytic (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (data : s.PeriodData) (ha : α.val ≤ u.val) (hγ : γ ∈ Set.Ioo (0:ℝ) 1)
    (hA : AnalyticAt ℝ A o) :
    AnalyticAt ℝ (contour D s α u γ A) (F.slice o α.width) := by
  have ht : AnalyticAt ℝ (fun T => 1+Boundary.phase s α u T) o :=
    analyticAt_const.add (Boundary.phase_analytic s ha)
  have h₀ : 1+Boundary.phase s α u o = 1 := by rw [Boundary.phase_zero data ha,add_zero]
  exact (orbit_analytic D hγ ht h₀ hA).comp_of_eq
    (Flow.Slot.put_analytic o α _) (F.put_slice o α.width)

theorem contour_sync (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : F.Solvable ι N r o V) (α u : Wide) (hγ : γ ∈ Set.Ioc (0:ℝ) 1)
    (A : F.Tables → (Fin r → ℝ) →L[ℝ] E) (z : Table.Map F.Tone) :
    sync.comp (contour D s α u γ A z) = contour D s α u γ A z :=
  orbit_sync D hγ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
