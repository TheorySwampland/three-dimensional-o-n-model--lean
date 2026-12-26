module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable.Window

/-! The complete set of charged table inequalities for finite lattice
windows. The two signs may use unrelated families on the same label
set, and the common spin unit is inserted separately at every slot. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian MeasureTheory
open Replica.Free (Dose)
open Collision.Ring (spinUnit spinUnit_pos)

variable {ν : State} {I : Type}

private theorem pos_map {f : I → Dose} (hf : ∀ i, 0 ≤ f i) (P : List I) : Pos (P.map f) := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  exact hf i

theorem lattice_result (hν : IsFreeBoundaryState betaChi ν) (p n : I → Dose)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i) :
    Stable.Result (fun P N => lattice ν (P.map p) (N.map n)) where
  symmetric := {
    perm := fun hP hN => lattice_perm ν (hP.map p) (hN.map n)
    neutral := fun P N h => (lattice_sign hν (pos_map hp P) (pos_map hn N)).2.2
      (by simpa only [List.length_map] using h)
    real := fun P N => (lattice_sign hν (pos_map hp P) (pos_map hn N)).1 }
  halfPlane := (lattice_halfPlane hν).pullPair p n (fun i _ => hp i) (fun i _ => hn i)
  edge x y P N := Top.Edge.pullPair p n
    (lattice_edge hν (hp x) (hn y) (pos_map hp P) (pos_map hn N))
  nonneg P N := (lattice_sign hν (pos_map hp P) (pos_map hn N)).2.1
  vacuum := by simp [lattice, Removal.value]
  remove x P N := by
    have h := lattice_remove hν (hp x) (pos_map hp P) (pos_map hn N)
    rw [Removal.mark_map] at h
    exact h

theorem table_result (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (v : ℕ)
    (p n : I → Dose) (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i) :
    Stable.Result (fun P N => table ν z v (P.map p) (N.map n)) := by
  have hc : 0 ≤ fun _ : I => spinUnit z v := fun _ => (spinUnit_pos z v).le
  have h := (lattice_result hν p n hp hn).scale _ _ hc hc
  unfold Stable.scaled at h
  simpa only [table, Stable.scaled, List.map_map, Function.comp_def] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
