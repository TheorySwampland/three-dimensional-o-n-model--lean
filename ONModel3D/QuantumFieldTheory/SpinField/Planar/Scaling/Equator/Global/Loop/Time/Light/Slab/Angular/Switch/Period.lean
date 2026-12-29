module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Gate

/-! # Writing a finite angular row in periodic coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy
open Equator.Plane (Bit place word)
open Equator.Plane.Bridge (Row hit hit_iff)
open Recovery.Plane.Sheet.Mirror (Gate)

variable {T : Type*} {n : ℕ} {s : Finset Bit}

/-- The source condition for a row recorded through the periodic site map. -/
def hitPeriod (q : Sweep.Site → T) (hfit : ∀ j ∈ s, j.2 < n) (x : Row s)
    (u : T → Bits n) : Prop :=
  ∀ j : ↥s, u (q j.val.1) ⟨j.val.2, hfit j j.prop⟩ = x j

theorem hitPeriod_iff_hit (q : Sweep.Site → T) (hfit : ∀ j ∈ s, j.2 < n) (x : Row s)
    {u : T → Bits n} {σ : SpinConfiguration 2}
    (hd : ∀ v, σ (place v) = canonical n (u (q v))) :
    hitPeriod q hfit x u ↔ σ ∈ hit x := by
  rw [hit_iff]
  unfold hitPeriod
  refine forall_congr' fun j => ?_
  have he : word σ j = u (q j.val.1) ⟨j.val.2, hfit j j.prop⟩ := by
    rw [Equator.Plane.word, hd]
    exact congrFun (read_canonical (u (q j.val.1))) ⟨j.val.2, hfit j j.prop⟩
  rw [he]

variable [DecidableEq T]

/-- Write a finite row through the periodic site map. -/
def writePeriod (q : Sweep.Site → T) (y : Row s) (u : T → Bits n) (i : T) (k : Fin n) : Bool :=
  if h : ∃ j : ↥s, q j.val.1 = i ∧ j.val.2 = k.val then y h.choose else u i k

/-- At a queried site with a unique preimage among the marked sites,
periodic writing agrees with writing the lattice row. -/
theorem writePeriod_apply (q : Sweep.Site → T) (y : Row s) (u : T → Bits n) (v : Sweep.Site)
    (hu : ∀ w ∈ s.image Prod.fst, q w = q v → w = v) :
    writePeriod q y u (q v) = write y (u ∘ q) v := by
  funext k
  have he : (∃ j : ↥s, q j.val.1 = q v ∧ j.val.2 = k.val) ↔ (v, k.val) ∈ s := by
    constructor
    · rintro ⟨j, hj, hk⟩
      have hv := hu j.val.1 (Finset.mem_image_of_mem _ j.prop) hj
      exact (Prod.ext hv hk : j.val = (v, k.val)) ▸ j.prop
    · intro h
      exact ⟨⟨(v, k.val), h⟩, rfl, rfl⟩
  rw [writePeriod, write]
  split
  · rename_i h
    rw [dite_eq_left (he.mp h)]
    have hv := hu h.choose.val.1 (Finset.mem_image_of_mem _ h.choose.prop) h.choose_spec.1
    exact congrArg y (Subtype.ext (Prod.ext hv h.choose_spec.2))
  · rename_i h
    rw [dite_eq_right (mt he.mpr h)]
    rfl

/-- A site outside the image of the marked sites retains its entire word. -/
theorem writePeriod_off (q : Sweep.Site → T) (y : Row s) (u : T → Bits n) (i : T)
    (hi : ∀ w ∈ s.image Prod.fst, q w ≠ i) : writePeriod q y u i = u i := by
  funext k
  rw [writePeriod, dite_eq_right]
  rintro ⟨j, hj, _⟩
  exact hi j.val.1 (Finset.mem_image_of_mem _ j.prop) hj

/-- On a queried site with no alias from another marked site, the rotation
gate is computed by the finite periodic write. -/
theorem change_period (q : Sweep.Site → T) {x y : Row s} (B : Gate x y)
    (hfit : ∀ j ∈ s, j.2 < n) {u : T → Bits n} {σ : SpinConfiguration 2}
    (hx : σ ∈ hit x) (hd : ∀ v, σ (place v) = canonical n (u (q v))) (v : Sweep.Site)
    (hu : ∀ w ∈ s.image Prod.fst, q w = q v → w = v) :
    B.change σ (place v) = canonical n (writePeriod q y u (q v)) := by
  rw [writePeriod_apply q y u v hu]
  exact change_canonical B hfit hx hd v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
