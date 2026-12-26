module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero

/-! Reflecting every lattice site transports the two lists of windows
through the same plane. For the front table this exchanges the two
families of labels, and conjugation restores the original signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open NonGaussian
open Replica.Free (Dose mirrorDose mirrorDose_apply)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : State}

namespace Cloud

theorem site_mirror (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (p q : List Site) :
    site ν z n (p.map (axisReflection i k)) (q.map (axisReflection i k)) = site ν z n p q := by
  have hz : siteMoment ν [] [] = 1 := by simp [siteMoment]
  simp only [site, List.length_map]
  congr 1
  simpa [mirrorLegs_legs, Replica.Free.physical_zero hν, tags_legs, hz] using
    Replica.Free.physical_mirror hν i k 0 (legs true p) (legs true q)

theorem table_mirror_re (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (P N : List Dose) :
    (table ν z n (P.map (mirrorDose i k)) (N.map (mirrorDose i k))).re =
      (table ν z n P N).re := by
  simp only [table_sample, sample_mirrorDose, site_mirror hν]

end Cloud

namespace Descent

theorem side_result (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    {x h y g : Dose} (hx : 0 ≤ x) (hh : 0 ≤ h) (hy : 0 ≤ y) (hg : 0 ≤ g) :
    Stable.Result (sideTable ν z n x h y g) :=
  Cloud.table_result hν z n (labels x g) (labels y h)
    (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)

theorem mirror_nonneg (i : Fin 3) (k : ℤ) {x : Dose} (hx : 0 ≤ x) : 0 ≤ mirrorDose i k x := by
  intro j
  rw [mirrorDose_apply]
  exact hx (axisReflection i k j)

theorem front_mirror (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) {x h : Dose} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    ∀ p q, front ν z n i k x h p q = front ν z n i k x h q p := by
  have hf : Stable.Result (front ν z n i k x h) :=
    side_result hν z n hx hh (mirror_nonneg i k hx) (mirror_nonneg i k hh)
  have hp : mirrorDose i k ∘ labels x (mirrorDose i k h) = labels (mirrorDose i k x) h := by
    funext b
    cases b <;> simp [labels]
  have hn : mirrorDose i k ∘ labels (mirrorDose i k x) h = labels x (mirrorDose i k h) := by
    funext b
    cases b <;> simp [labels]
  intro p q
  rw [hf.symmetric.real p q, hf.symmetric.real q p]
  apply congrArg Complex.ofReal
  unfold front sideTable
  rw [← Cloud.table_mirror_re hν z n i k, Cloud.table_comm_re, List.map_map, List.map_map, hp, hn]

end Descent
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
