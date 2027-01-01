module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw
import Mathlib.Tactic.Abel

/-! Recover the exterior integral from its scalar shell series, including the entire tail beyond the initial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical

open Network.Flow.Room (Cut Proper Inside Enclosure LocalAt socket)
open Network.Flow.Mark.Tree (nodes mem_nodes)
variable {κ T : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {q g : Sphere}
    {w v : Family} {n : ℕ} {a : Fin w.1} {y : Point 2}

open Network.Flow.Joint.Density (pointSet indexed tipAt)
open Flow.Room (slot_eq)
open Filter MeasureTheory
open Flow.Mark (Leg)
open scoped Classical
variable {ι : Type}

open Flow.Joint.Density (Sums)
open Flow.Joint.Density.Annulus (Total total remote far)
open Chain (edgeRadius edge_mono exterior_band)
open Module
open scoped Topology

theorem covered (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) (w : Family) :
    tail F N g = ⋃ j, remote F N (w,g) j := by
  have hp : 0 < g.2.val*F.period^N.hollow := mul_pos g.2.property (pow_pos F.period_pos _)
  have hlim : Tendsto (edgeRadius F N g) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < F.ratio.val from one_lt_pow₀ F.period_gt F.long_pos)).const_mul_atTop hp
  have h₀ : edgeRadius F N g 0 = g.2.val*F.period^N.hollow := by
    rw [edgeRadius,pow_zero,mul_one]
  ext z
  rw [Set.mem_iUnion]
  constructor
  · intro hz
    have he : ∃ j, radius (z-g.1) < edgeRadius F N g j :=
      (hlim.eventually (eventually_gt_atTop _)).exists
    have ht := Nat.find_spec he
    cases hj : Nat.find he with
    | zero =>
      rw [hj,h₀] at ht
      exact False.elim (ht.not_ge hz)
    | succ j =>
      rw [hj] at ht
      exact ⟨j,le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega)),ht⟩
  rintro ⟨j,hj⟩
  exact h₀.ge.trans ((edge_mono F N g (Nat.zero_le j)).trans hj.1)

theorem tail_sum {J : Type} [CommRing J] [Algebra ℝ J] (I : Family → Point 2 → J)
    {s : J} (hi : ∀ μ : Dual ℝ J, IntegrableOn (fun z => μ (I w z)) (tail F N g))
    (ht : ∀ j, Total (remote F N (w,g) j) (I w) (far F N I (w,g) j))
    (hs : Sums (far F N I (w,g)) s) :
    Total (tail F N g) (I w) s := by
  have hd : Pairwise (fun i j => Disjoint (remote F N (w,g) i) (remote F N (w,g) j)) := by
    intro i j hij
    rw [exterior_band,exterior_band]
    rcases lt_or_gt_of_ne hij with h|h
    · exact band_disjoint (edge_mono F N g h)
    exact (band_disjoint (x := g.1) (a := edgeRadius F N g j)
      (d := edgeRadius F N g (i+1)) (edge_mono F N g h)).symm
  have hm (j : ℕ) : MeasurableSet (remote F N (w,g) j) := by
    rw [exterior_band]
    exact band_measurable ..
  intro μ
  refine ⟨hi μ,?_⟩
  have hu := hi μ
  rw [covered F N g w] at hu ⊢
  exact HasSum.unique ((hs μ).congr_fun (fun j => (ht j μ).2.symm))
    (hasSum_integral_iUnion hm hd hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
