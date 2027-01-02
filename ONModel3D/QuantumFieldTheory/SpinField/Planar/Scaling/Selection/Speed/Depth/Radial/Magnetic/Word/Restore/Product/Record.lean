module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Slot

/-! Membership in the original, ungrown layout holds simultaneously for every fine test site and every reporting word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

open Shield.Lattice (Scene Query axis MeshScale)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)

variable [Fintype I] {ℓ : ℕ} {b : Site} {σ : Sensor L}
    {g : Menu ν m N η χ c₀} {i : Position d} {c : Chart m n H t p d}

namespace Chart

open Chain.Scale.Report.Gain
open Shield.Lattice (centerAt)
open Shield.Raw.Gate (Under)
variable {x : Site} {T : Finset Site}

open Shield.Cascade.Placement (shell)
open Shield.Raw.Gate (ports ringLetters read_test)
open Shield.Lattice.Scene (windows)

variable {σ₀ : Sensor (L.grow (k+1))}

theorem reporting_nodes (f : c.RingScene ℓ k i₀ g.R i σ₀) (x : Site)
    (hx : x ∈ shell (c.u i) (c.z i)) : (c.level i₀ i,x) ∈ L.nodes :=
  (L.node_iff (k+1) _ x).mp (f.present_all _ (mem_sdiff.mp hx).1)

theorem joint_nodes (h : Scheme g H t θ)
    (f : ∀ i, c.RingScene ℓ k i₀ g.R i σ₀)
    {U : Position d → Finset Site}
    (hT : ∀ i, (U i : Set Site) ⊆ Division.center n ⁻¹' annuli p t d i)
    (x : Site) (hx : x ∈ univ.biUnion U) : (i₀,x) ∈ L.nodes := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact restart_site h (f i) (hT i hi)

theorem central_test {B U : Type} [Nonempty U] (b₀ : U → B)
    (h : Scheme g H t θ) (f : c.RingScene ℓ k i₀ g.R i σ)
    (hT : (T : Set Site) ⊆ Division.center n ⁻¹' annuli p t d i)
    {X : (Site → B) → ℝ} (hx : DependsOn X (T : Set Site)) :
    (ports L b₀ (k+1+c.level i₀ i) (Trace.window (4*c.u i) (c.z i))).Test
      (Trace.window (2*c.u i) (c.z i)) (Trace.window (4*c.u i) (c.z i))
      (ringLetters L b₀ (k+1+c.level i₀ i) (shell (c.u i) (c.z i)))
      (fun x => X (b₀ ∘ L.atom (k+1+i₀) x)) id :=
  read_test (windows (by omega)) (under h f hT) hx

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
