module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Collar

/-! If the probe collar fits inside the recorded region then the probe wall is determined. Whole-tree recording also preserves any central letter test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Shield.Layer (Issue Sensor Spot)
open Shield.Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

open Shield.Layer (Below)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {h e l : ℕ} {a₀ b₀ : Site} {T : Finset Site}

open Shield.Layer (Scope)
open Shield.Layer.Sensor (board pins children)
open Shield.Raw (Evidence)
open Shield.Raw.Gate (Recorded ringLetters letters_eq)

variable {B U : Type} {b₁ : U → B} {S : Set Space}

open Shield.Layer (total)
open History (Stage)
open Recovery.Letter (Word)
open MeasureTheory
open Shield.Raw (Weight)

namespace MeshScale

theorem saved (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (s : Query L n ℓ N v R o)
    (ha : ∀ y, dist (u.center L (source s.val)) y ≤ (R+2:ℝ)*u.side N → y ∈ S) :
    (total (L.letter B U) (neighborhood (patch L ℓ (source s.val) R))
      (forest L (source s.val) R)).Adds (u.reserve ℓ σ b₁ S).read := by
  have hfit := g.fits (d := 0) (mask := fun _ => False) s
  refine ⟨fun _ hp => (spins_mem (σ := σ) (b₁ := b₁)).mpr ⟨g.margin s.property hp,ha _ (u.collar g s hp)⟩,
    fun _ _ he x hx => he x ((cell_mem (b₁ := b₁) (σ := σ)).mpr ?_)⟩
  intro j hj
  have hh : j ∈ forest L (source s.val) R := hj _ (forest_closed L (source s.val) R) hx
  exact ⟨ha _ (u.tree g s hh),fun _ hp =>
    ha _ (u.collar g s (subset_neighborhood _ (hfit.below _ hh hp)))⟩

theorem test_saved [Nonempty U] (u : MeshScale m)
    (b₁ : U → B) {X : (Site → B) → ℝ} (hx : DependsOn X (T : Set Site))
    (hT : ∀ p ∈ T, ∀ hp : (h,p) ∈ L.nodes, u.contained ℓ σ S (.inr ⟨(h,p),hp⟩)) :
    Recorded (Λ := L.region) (u.reserve ℓ σ b₁ S).read
      (fun y => X (b₁ ∘ L.atom h y.2)) := by
  intro x y hxy
  have h := (u.letters_add σ b₁ hT).same hxy
  exact hx (letters_eq.mp h.2.symm)

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {a : List (Stage (Word B m × U))} {mask : Issue L a.length → Prop}
    {μ : Weight L.region (L.State B U)}

theorem wall (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (s : Query L a.length ℓ N v R o)
    (ha : ∀ y, dist (u.center L (source s.val)) y ≤ (R+2:ℝ)*u.side N → y ∈ S) :
    ((g.dossier d mask s).probe σ b₁ a μ).wall.Adds (u.reserve ℓ σ b₁ S).read :=
  ((g.dossier d mask s).wall σ b₁ μ (g.fits s)).trans (u.saved g s ha)

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
