module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Path
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Choice
import Mathlib.Tactic

/-! Connect points in a fixed coordinate plane one coordinate at a
time. Each face connects to a corner with all coordinates positive,
so this also proves connectivity of the full cube boundary. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Path

open Finset Function
open PhaseDiagram.Pressure (box_mem_iff)
open PhaseDiagram.Decay.Radial (rad rad_le_iff natAbs_le_rad exists_rad mem_box_iff)

variable {n : ℕ} {S : Site → Prop} {u v : Site} {k : Fin 3}

private theorem unit_step (u : Site) (j : Fin 3) (t : ℤ) :
    Adj (update u j t) (update u j (t+1)) := by
  refine ⟨j,.inl ?_⟩
  ext i
  by_cases hi : i = j
  · subst i
    simp
  simp [hi]

theorem face (hu : u ∈ box n) (hv : v ∈ box n) (he : u k = v k)
    (hs : ∀ y ∈ box n, y k = v k → S y) : Path S u v := by
  have walk (s : Finset (Fin 3)) : ∀ z ∈ box n, z k = v k →
      (∀ i ∉ s, z i = v i) → Path S z v := by
    induction s using Finset.induction_on with
    | empty =>
      intro z _ _ h
      rw [show z = v from funext fun i => h i (notMem_empty _)]
      exact nil _
    | @insert j s hj ih =>
      intro z hz hzk h
      by_cases hkj : k = j
      · subst j
        exact ih z hz hzk fun i hi => by
          by_cases hik : i = k
          · exact hik ▸ hzk
          exact h i (by simp [hik,hi])
      let f := fun t : ℤ => update z j t
      have hb (t : ℤ) (hl : min (z j) (v j) ≤ t) (hr : t ≤ max (z j) (v j)) :
          f t ∈ box n := by
        rw [box_mem_iff]
        intro i
        by_cases hij : i = j
        · subst i
          simp only [f,update_self]
          have h₁ := (box_mem_iff z n).mp hz j
          have h₂ := (box_mem_iff v n).mp hv j
          omega
        simpa [f,hij] using (box_mem_iff z n).mp hz i
      have hp : Path S (f (z j)) (f (v j)) :=
        segment (unit_step z j) fun t hl hr => hs _ (hb t hl hr) (by simp [hkj,hzk])
      rw [show f (z j) = z by simp [f]] at hp
      refine hp.trans (ih _ (hb _ (min_le_right ..) (le_max_right ..)) ?_ ?_)
      · simp [f,hkj,hzk]
      intro i hi
      by_cases hij : i = j
      · simp [f,hij]
      simpa [f,hij] using h i (by simp [hi,hij])
  exact walk univ u hu he fun _ h => (h (mem_univ _)).elim

private theorem shell_of_coord (hn : 0 < n) (hu : u ∈ box n) (he : (u k).natAbs = n) :
    u ∈ shell n :=
  (mem_shell hn).mpr (le_antisymm (mem_box_iff.mp hu) (he ▸ natAbs_le_rad u k))

private theorem corner (hn : 0 < n) (hu : u ∈ shell n) :
    Path (fun y => y ∈ shell n) u (fun _ => n) := by
  obtain ⟨k,hk⟩ := exists_rad u
  rw [(mem_shell hn).mp hu] at hk
  let c : Site := fun _ => n
  let z := update c k (u k)
  have hc : c ∈ box n := mem_box_iff.mpr (rad_le_iff.mpr fun i => by simp [c])
  have hz : z ∈ box n := by
    refine mem_box_iff.mpr (rad_le_iff.mpr fun i => ?_)
    by_cases h : i = k
    · simp [z,h,hk]
    simp [z,h,c]
  obtain ⟨l,hl⟩ := exists_ne k
  refine (face (S := fun y => y ∈ shell n) (k := k) (mem_sdiff.mp hu).1 hz
    (by simp [z]) ?_).trans (face (k := l) hz hc (by simp [z,hl,c]) ?_)
  · exact fun y hy he => shell_of_coord (k := k) hn hy (by simp [he,z,hk])
  exact fun y hy he => shell_of_coord (k := l) hn hy (by simp [he])

theorem boundary (hn : 0 < n) (hu : u ∈ shell n) (hv : v ∈ shell n) :
    Path (fun y => y ∈ shell n) u v :=
  (corner hn hu).trans (corner hn hv).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Path
