module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Collision Collision.Descent
open Cloud (table)
open Replica.Free (Dose mirrorDose)
open List (replicate)

variable {ν : State} {x h y g : Dose}

theorem parallel (hν : Active ν) (z : UnitFn) (v : ℕ)
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hy : 0 ≤ y) (hg : 0 ≤ g) :
    Parallel (sideTable ν z v x h y g) (sideTable ν z v h x y g) := by
  have hb (m n : ℕ) := Active.table_group hν z v (Collision.Descent.repeated_pos hg n) (Collision.Descent.repeated_pos hy n)
    (Collision.Descent.repeated_pos hx m) (Collision.Descent.repeated_pos hh m) (by rw [List.length_replicate, List.length_replicate])
  have hp (m n : ℕ) :
      (table ν z v (replicate n g) (replicate n y)).re *
        (table ν z v (replicate m x) (replicate m h)).re =
      entry (sideTable ν z v x h y g) m 0 0 m * entry (sideTable ν z v x h y g) 0 n n 0 := by
    simp only [entry_sideTable, List.replicate_zero, List.nil_append, List.append_nil]
    exact mul_comm _ _
  constructor
  · intro m n
    have hu := (hb m n).upper
    rwa [Collision.Descent.combined, hp, loss_eq_error] at hu
  · intro m n
    have hl := (hb m n).lower
    rwa [Collision.Descent.combined, hp, loss_eq_error] at hl


theorem side_result (hν : Active ν) (z : UnitFn) (n : ℕ)
    {x h y g : Dose} (hx : 0 ≤ x) (hh : 0 ≤ h) (hy : 0 ≤ y) (hg : 0 ≤ g) :
    Stable.Result (sideTable ν z n x h y g) :=
  Active.table_result hν z n (labels x g) (labels y h)
    (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)


theorem front_mirror (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) {x h : Dose} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    ∀ p q, front ν z n i k x h p q = front ν z n i k x h q p := by
  have hf : Stable.Result (front ν z n i k x h) :=
    Active.side_result hν z n hx hh (mirror_nonneg i k hx) (mirror_nonneg i k hh)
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
  rw [← Active.table_mirror_re hν z n i k, Cloud.table_comm_re, List.map_map, List.map_map, hp, hn]


theorem surface {ν : State} (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) {x h : Dose} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    Surface (front ν z n i k x h) (back ν z n i k x h) where
  toParallel := Active.parallel hν z n hx hh (mirror_nonneg i k hx) (mirror_nonneg i k hh)
  direct := Active.side_result hν z n hx hh (mirror_nonneg i k hx) (mirror_nonneg i k hh)
  reverse := Active.side_result hν z n hh hx (mirror_nonneg i k hx) (mirror_nonneg i k hh)
  mirror := Active.front_mirror hν z n i k hx hh


theorem entry_front {ν : State} (_hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (x h : Dose) (a b c d : ℕ) :
    entry (front ν z n i k x h) a b c d =
      Cloud.one ν z n i k (List.replicate c x) (List.replicate b h)
        (List.replicate a x) (List.replicate d h) := by
  rw [front, entry_sideTable, Cloud.one, List.map_replicate, List.map_replicate]
  exact congrArg Complex.re (Cloud.table_perm ν z n List.perm_append_comm (List.Perm.refl _))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
