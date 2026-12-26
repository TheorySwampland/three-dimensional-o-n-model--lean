module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Estimate

/-! Finitely supported magnetic windows. Signs are needed only for
positivity and charge selection. Conjugation exchanges the two lists
for every real dose and every state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open MeasureTheory NonGaussian
open Replica.Free (Dose)
open Removal (Positive All value)

variable {ν : State} {P Q N M : List Dose}

theorem smear_positive {w : Dose} (hw : 0 ≤ w) : Positive (smear w) :=
  Removal.positive_sum w.support w (fun i => hw i)

theorem smear_all (hp : Pos P) : All (P.map smear) := by
  intro u hu
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
  exact smear_positive (hp w hw)

theorem lattice_sign (hν : IsFreeBoundaryState betaChi ν) (hp : Pos P) (hn : Pos N) :
    Removal.Sign (lattice ν P N) (P.length ≠ N.length) := by
  simpa only [lattice, List.length_map] using Removal.sign hν (smear_all hp) (smear_all hn)

theorem lattice_perm (ν : State) (hp : P.Perm Q) (hn : N.Perm M) :
    lattice ν P N = lattice ν Q M := by
  unfold lattice value
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [((hp.map smear).map (fun u => u σ)).prod_eq, ((hn.map smear).map (fun u => u σ)).prod_eq]

theorem lattice_swap (ν : State) (P N : List Dose) :
    lattice ν P N = starRingEnd ℂ (lattice ν N P) := by
  unfold lattice value
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [map_mul, starRingEnd_apply, starRingEnd_apply, starRingEnd_apply, star_star, mul_comm]

theorem lattice_comm (ν : State) (P N : List Dose) :
    (lattice ν P N).re = (lattice ν N P).re := by
  rw [lattice_swap, Complex.conj_re]

theorem table_comm_re (ν : State) (z : UnitFn) (v : ℕ) (P N : List Dose) :
    (table ν z v P N).re = (table ν z v N P).re := by
  simp only [table, Stable.scaled, Complex.re_ofReal_mul]
  rw [lattice_comm, mul_comm (P.map _).prod]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
