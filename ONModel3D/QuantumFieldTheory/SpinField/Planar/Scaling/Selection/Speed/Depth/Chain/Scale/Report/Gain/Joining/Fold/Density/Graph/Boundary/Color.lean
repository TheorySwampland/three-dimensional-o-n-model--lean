module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Adjust

/-! Correct each color using the matrix with the corresponding point and keep the original order of the finite slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network
open Fold.Time
open Network.Flow (Wide Frame)
open Chart.Phase (along geometric folded)
open scoped Topology _root_.Ring Classical

variable {P : Type} [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    {r : ℕ} {τ θ : ℝ} {κ : Type} {F : Frame κ} {o : F.Tables}
    {S : F.Quantity o (P × (Fin 2 × Fin r))}

local notation "G₀" => Fin r → ℝ
local notation "W₀" => P → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ
local notation "A₀" => (Fin r → ℝ) →L[ℝ] P → ℝ

def color (h : Flat τ S) (c : Fin 2) :
    Flat τ (S.pull (fun p : P × Fin r => (p.1,c,p.2)) .of_discrete) :=
  h.pull (fun p : P × Fin r => (p.1,c,p.2)) .of_discrete

def paint : (Fin 2 → (A₀)) →L[ℝ] Table.Map (Wide × (P × (Fin 2 × Fin r))) :=
  (Flow.pullback Prod.snd measurable_snd (fun _ => 1) measurable_const zero_le_one
    fun _ => (abs_one (α := ℝ)).le).comp
    (Flow.collect (fun p =>
      (Flow.entry p.1 p.2.2).comp (ContinuousLinearMap.proj p.2.1)))

theorem paint_apply (A : Fin 2 → (A₀)) (u : Wide) (p : P) (c : Fin 2) (j : Fin r) :
    paint A (u,p,c,j) = Flow.entry p j (A c) := by
  change 1 * Flow.collect (fun q : P × Fin 2 × Fin r =>
    (Flow.entry q.1 q.2.2).comp (ContinuousLinearMap.proj q.2.1)) A (p,c,j) = _
  rw [one_mul,Flow.collect_apply]
  rfl

def adjust_colors (h : Flat τ S) (ht : 0 < τ)
    {A : Fin 2 → F.Tables → (A₀)} (ha : ∀ c, AnalyticAt ℝ (A c) o) : Flat τ S :=
  h.adjust ht (((paint (P := P) (r := r)).analyticAt _).comp (AnalyticAt.pi ha))

theorem color_apply (h : Flat τ S) (c : Fin 2) (T : F.Tables) (u : Wide) (n : ℤ)
    (p : P) (j : Fin r) :
    (color h c).map T (u,n,p,j) = h.map T (u,n,p,c,j) := one_mul _

theorem adjust_colors_map (h : Flat τ S) (ht : 0 < τ)
    {A : Fin 2 → F.Tables → (A₀)} (ha : ∀ c, AnalyticAt ℝ (A c) o)
    (c : Fin 2) (T : F.Tables) :
    (color (adjust_colors h ht ha) c).map T = (adjust (color h c) ht (ha c)).map T := by
  refine Table.ext fun ⟨u,n,p,j⟩ => ?_
  rw [color_apply,adjust_colors,Flat.adjust_apply,adjust,Flat.adjust_apply,color_apply]
  simp only [Function.comp_apply,paint_apply,table_apply]

theorem adjust_colors_value (h : Flat τ S) (ht : 0 < τ)
    {A : Fin 2 → F.Tables → (A₀)} (ha : ∀ c, AnalyticAt ℝ (A c) o)
    (c : Fin 2) (T : F.Tables) (u : Wide) (hθ : τ < θ) {M : M₀}
    (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i) :
    value (color (adjust_colors h ht ha) c) u θ M T =
      value (color h c) u θ M T + (A c T).comp M := by
  rw [← adjust_value (color h c) ht (ha c) T u hθ hu he]
  unfold value
  rw [adjust_colors_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
