module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! A record retaining only the open bonds inside either end collar.
The unspecified middle bonds are erased, without wiring together distinct components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

variable {A : Finset Site} {s L : ℕ} {ω ρ : BondState A} {i : Fin 2} {x y z : Site}

theorem refl (ω : BondState A) (i : Fin 2) (x : Site) : connected ω i x x :=
  Relation.EqvGen.refl _

theorem symm (h : connected ω i x y) : connected ω i y x :=
  Relation.EqvGen.symm _ _ h

theorem trans (h : connected ω i x y) (h' : connected ω i y z) : connected ω i x z :=
  Relation.EqvGen.trans _ _ _ h h'

theorem preserve {P : Site → Prop}
    (h : ∀ e : ↥(internalBonds A), ω i e = true → (P e.val.1 ↔ P (target e.val)))
    (hc : connected ω i x y) : P x ↔ P y := by
  induction hc with
  | rel _ _ he =>
    obtain ⟨e, he', rfl, rfl⟩ := he
    exact h e he'
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def retain (s L : ℕ) (x y : Site) : Prop :=
  (x ∈ box (2 * s) ∧ y ∈ box (2 * s)) ∨
    (x ∉ box (L / 2 - 1) ∧ y ∉ box (L / 2 - 1))

open Classical in
def record (s L : ℕ) (ω : BondState A) : BondState A :=
  fun i e => if retain s L e.val.1 (target e.val) then ω i e else false

theorem record_true (e : ↥(internalBonds A)) :
    record s L ω i e = true ↔ retain s L e.val.1 (target e.val) ∧ ω i e = true := by
  classical
  by_cases h : retain s L e.val.1 (target e.val) <;> simp [record, h]

theorem record_sub (hc : connected (record s L ω) i x y) : connected ω i x y := by
  induction hc with
  | rel _ _ he =>
    obtain ⟨e, he', rfl, rfl⟩ := he
    exact Relation.EqvGen.rel _ _ ⟨e, ((record_true e).mp he').2, rfl, rfl⟩
  | refl => exact refl _ _ _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih ih' => exact trans ih ih'

private theorem step (e : Site × Fin 3) : dist e.1 (target e) ≤ 1 := by
  rw [target, dist_comm, dist_eq_norm, add_comm e.1, add_sub_cancel_right, Pi.norm_single]
  simp

/-- Follow an open connection until its first visit to a boundary wall.
No information about any middle bond is needed to recover the prefix. -/
theorem hits_wall {U : Set Site} {W : Finset Site} (hx : x ∈ U) (hy : y ∉ U)
    (keep : ∀ u ∈ U, ∀ v ∈ U, retain s L u v)
    (stay : ∀ u ∈ U, u ∉ W → ∀ v, dist u v ≤ 1 → v ∈ U)
    (h : connected ω i x y) :
    ∃ z ∈ W, connected (record s L ω) i x z := by
  by_contra hmiss
  let P (v : Site) := v ∈ U ∧ connected (record s L ω) i x v
  have inside {v w : Site} (hv : P v) (hvw : dist v w ≤ 1) : w ∈ U :=
    stay v hv.1 (fun hw => hmiss ⟨v, hw, hv.2⟩) w hvw
  have both (e : ↥(internalBonds A)) (he : ω i e = true)
      (ha : e.val.1 ∈ U) (hb : target e.val ∈ U) :
      connected (record s L ω) i e.val.1 (target e.val) :=
    Relation.EqvGen.rel _ _ ⟨e, (record_true e).mpr ⟨keep _ ha _ hb, he⟩, rfl, rfl⟩
  have closed (e : ↥(internalBonds A)) (he : ω i e = true) :
      P e.val.1 ↔ P (target e.val) := by
    have hed := step e.val
    constructor
    · intro hu
      have hv := inside hu hed
      exact ⟨hv, trans hu.2 (both e he hu.1 hv)⟩
    · intro hv
      rw [dist_comm] at hed
      have hu := inside hv hed
      exact ⟨hu, trans hv.2 (symm (both e he hu hv.1))⟩
  exact hy ((preserve (P := P) closed h).mp ⟨hx, refl _ _ _⟩).1

private theorem box_mono {r R : ℕ} (hr : r ≤ R) : box r ⊆ box R :=
  fun _ hx => Critical.mem_box_norm.mpr
    ((Critical.mem_box_norm.mp hx).trans (Nat.cast_le.mpr hr))

private theorem step_box {r : ℕ} (hr : 1 ≤ r) (hx : x ∈ box (r - 1))
    (hxy : dist x y ≤ 1) : y ∈ box r := by
  have hu := Critical.mem_box_norm.mp hx
  rw [Nat.cast_sub hr, Nat.cast_one] at hu
  rw [Critical.mem_box_norm, ← dist_zero_left]
  exact (dist_triangle _ x _).trans (by rw [dist_zero_left]; linarith)

theorem hits_inner (hs : 1 ≤ s) (hL : 64 * s ≤ L) (hx : x ∈ cubeWall s)
    (hy : y ∈ cubeWall L) (h : connected ω i x y) :
    ∃ z ∈ cubeWall (2 * s), connected (record s L ω) i x z := by
  refine hits_wall (U := (box (2 * s) : Set Site))
    (box_mono (by omega : s ≤ 2 * s) (Finset.mem_sdiff.mp hx).1)
    (fun h' => (Finset.mem_sdiff.mp hy).2 (box_mono (by omega : 2 * s ≤ L - 1) h'))
    (fun _ hu _ hv => .inl ⟨hu, hv⟩) ?_ h
  intro u hu hW v huv
  have he : u ∈ box (2 * s - 1) := by
    by_contra hn
    exact hW (Finset.mem_sdiff.mpr ⟨hu, hn⟩)
  exact step_box (by omega : 1 ≤ 2 * s) he huv

theorem hits_outer (hs : 1 ≤ s) (hL : 64 * s ≤ L) (hx : x ∈ cubeWall s)
    (hy : y ∈ cubeWall L) (h : connected ω i x y) :
    ∃ z ∈ cubeWall (L / 2), connected (record s L ω) i y z := by
  refine hits_wall (U := {u | u ∉ box (L / 2 - 1)})
    (fun h' => (Finset.mem_sdiff.mp hy).2 (box_mono (by omega : L / 2 - 1 ≤ L - 1) h'))
    (fun h' => h' (box_mono (by omega : s ≤ L / 2 - 1) (Finset.mem_sdiff.mp hx).1))
    (fun _ hu _ hv => .inr ⟨hu, hv⟩) ?_ (symm h)
  intro u hu hW v huv hv
  rw [dist_comm] at huv
  exact hW (Finset.mem_sdiff.mpr ⟨step_box (by omega : 1 ≤ L / 2) hv huv, hu⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
