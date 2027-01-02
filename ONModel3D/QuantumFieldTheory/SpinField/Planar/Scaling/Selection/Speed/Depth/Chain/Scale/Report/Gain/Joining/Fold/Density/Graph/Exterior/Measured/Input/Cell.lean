module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! On each actual open shell, every function of the observed lattice site is integrable. Only finitely many of the half-open lattice cells meet the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input

open Critical Network Network.Flow Finset MeasureTheory PowerSeries
open WordJet (Direction testNorm)
open Flow.Mark (Space Book Leg token)
open Lag.Puncture.Tile (address)
open QFTInfra.Foundation (Point)
open Lag.Endcap
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Sphere) (w : Multiset Leg)


open Lag.Puncture
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Letter.Period.Magnetic.Recovery.Local

theorem integral_on_cells (a : Spacing) (c : Point 2) (f : Site → ℝ)
    {E : Set (Point 2)} (R : ℝ) (h : ∀ z ∈ E, radius (z-c) < R) :
    IntegrableOn (fun z => f (address a.val c z)) E := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((R+a.val)/a.val)
  refine (Tile.integrable a.property c (box n) f).mono_set fun z hz => ?_
  have hu := (Collision.norm_le_radius _).trans (h z hz).le
  have hd := Grid.distance a.property
    (show z-c ∈ Grid.tile a.val (address a.val c z) from Grid.mem_tile.mpr rfl)
  have hh := (abs_le.mp ((abs_norm_sub_norm_le ..).trans hd)).1
  rw [Grid.point,norm_smul_of_nonneg a.property.le,embed_norm] at hh
  rw [Tile.mem_tiles,mem_box_norm]
  refine le_trans ?_ hn
  rw [le_div_iff₀ a.property,mul_comm]
  linarith only [hu,hh]

theorem integrable (a : Spacing) (f : Site → ℝ) :
    IntegrableOn (fun z => f (address a.val 0 z)) (region F N g) := by
  refine integral_on_cells a 0 f (g.2.val * F.period^N.hollow * F.ratio.val^(0+0+1:ℕ))
    fun _ hz => hz.2

theorem integrable_remote (a : Spacing) (v : Flow.Family) (n : ℕ) (f : Site → ℝ) :
    IntegrableOn (fun z => f (address a.val g.1 z))
      (Flow.Joint.Density.Annulus.remote F N (v,g) n) :=
  integral_on_cells a g.1 f (g.2.val * F.period^N.hollow * F.ratio.val^(n+0+1))
    fun _ hz => hz.2

theorem measurable_region : MeasurableSet (region F N g) :=
  (measurable_const.prodMk measurable_id') (F.measurableSet_beyond N measurable_id 0)

theorem remote (v : Flow.Family) (j : ℕ) :
    Flow.Joint.Density.Annulus.remote F N (v,g) j =
      (fun z => z-g.1) ⁻¹' region F N (Book.sphere F.ratio g j) := by
  ext z
  simp only [region,Flow.Joint.Density.Annulus.remote,Frame.beyond,Set.mem_preimage,Set.mem_ofPred_eq,
    Book.sphere,id_eq,sub_zero,Nat.add_zero,pow_zero,mul_one]
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
