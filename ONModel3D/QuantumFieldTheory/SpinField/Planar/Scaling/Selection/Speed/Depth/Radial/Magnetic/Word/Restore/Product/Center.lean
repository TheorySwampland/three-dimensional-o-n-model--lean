module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Inner
import Mathlib.Tactic.Linarith

/-! Every fine letter read for a physical annulus has a node in the restart and lies under a node of the inner window. -/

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

theorem inner_site (h : Scheme g H t θ) (c : Chart m n H t p d) (k i₀ : ℕ)
    (hx : Division.center n x ∈ annuli p t d i) :
    let u := ruler m n k i₀
    let j := rawLevel k i₀ (c.depth i)
    dist (axis (u.side j) (c.z i)) (axis (u.side (k+1+i₀+1)) x) + u.side j/2 ≤
      (2*c.u i:ℕ) * u.side j := by
  have ht : 4 ≤ t := (by norm_num : (4:ℝ) ≤ 100).trans h.large
  have ha := c.inner h.wide ht i
  have he := c.at_base k i₀ x
  simp only [rawLevel,Nat.add_zero] at he
  dsimp only
  rw [he,c.at_raw_level]
  linarith only [ha.1,ha.2.1,c.near i,(fine_support i hx).2,
    dist_triangle (axis (c.a (c.depth i)) (c.z i)) (p i.1).x (Division.center n x),
    reach_pos p ht i]

theorem under (h : Scheme g H t θ) (f : c.RingScene ℓ k i₀ g.R i σ)
    (hT : (T : Set Site) ⊆ Division.center n ⁻¹' annuli p t d i) :
    Under L (k+1+i₀) (k+1+c.level i₀ i) T (Trace.window (2*c.u i) (c.z i)) := by
  apply f.under (by omega) (by omega)
  intro x hx
  exact (ruler m n k i₀).inner ℓ _ _ _ _ (inner_site h c k i₀ (hT hx))

theorem restart_site (h : Scheme g H t θ)
    {σ : Sensor (L.grow (k+1))}
    (f : c.RingScene ℓ k i₀ g.R i σ)
    (hx : Division.center n x ∈ annuli p t d i) :
    (i₀,x) ∈ L.nodes := by
  refine (ruler m n k i₀).present f (by omega) ?_
  exact (inner_site h c k i₀ hx).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ((ruler m n k i₀).positive _).le)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
