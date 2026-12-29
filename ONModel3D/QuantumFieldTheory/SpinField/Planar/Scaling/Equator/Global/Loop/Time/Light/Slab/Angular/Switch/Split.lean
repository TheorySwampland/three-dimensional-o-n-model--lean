module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Period

/-! # Local and complementary data of a periodic angular record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)

variable {T : Type*} {n : ℕ} {s : Finset Bit}
  (q : Sweep.Site → T) (hfit : ∀ j ∈ s, j.2 < n)

/-- The periodic address of a marked bit. -/
def periodAddress (j : ↥s) : T × Fin n :=
  (q j.val.1, ⟨j.val.2, hfit j j.prop⟩)

theorem periodAddress_injective (hq : Set.InjOn q (↑(s.image Prod.fst))) :
    Function.Injective (periodAddress q hfit) := by
  intro j k h
  apply Subtype.ext
  refine Prod.ext (hq (Finset.mem_image_of_mem _ j.prop)
    (Finset.mem_image_of_mem _ k.prop) (congrArg Prod.fst h)) ?_
  exact congrArg (fun p : T × Fin n => p.2.val) h

/-- Read exactly the marked coordinates of a periodic field. -/
def periodRead (u : T → Bits n) : Row s :=
  fun j => u (periodAddress q hfit j).1 (periodAddress q hfit j).2

theorem hitPeriod_iff_read (x : Row s) (u : T → Bits n) :
    hitPeriod q hfit x u ↔ periodRead q hfit u = x :=
  funext_iff.symm

variable [DecidableEq T]

/-- The marked bits considered as addresses in the finite ambient field. -/
def periodSupport : Finset (T × Fin n) :=
  Finset.univ.image (periodAddress q hfit)

theorem mem_periodSupport_iff (p : T × Fin n) :
    p ∈ periodSupport q hfit ↔ ∃ j : ↥s, q j.val.1 = p.1 ∧ j.val.2 = p.2.val := by
  simp [periodSupport, periodAddress, Prod.ext_iff, Fin.ext_iff]

/-- Read the periodic coordinates outside the marked set. -/
def periodRest (u : T → Bits n) : {p : T × Fin n // p ∉ periodSupport q hfit} → Bool :=
  fun p => u p.val.1 p.val.2

theorem periodRead_write (hq : Set.InjOn q (↑(s.image Prod.fst))) (y : Row s) (u : T → Bits n) :
    periodRead q hfit (writePeriod q y u) = y := by
  funext j
  change writePeriod q y u (q j.val.1) ⟨j.val.2, hfit j j.prop⟩ = y j
  have h : ∃ k : ↥s, q k.val.1 = q j.val.1 ∧ k.val.2 = j.val.2 := ⟨j, rfl, rfl⟩
  rw [writePeriod, dite_eq_left h]
  apply congrArg y (periodAddress_injective q hfit hq ?_)
  exact Prod.ext h.choose_spec.1 (Fin.ext h.choose_spec.2)

theorem periodRest_write (y : Row s) (u : T → Bits n) :
    periodRest q hfit (writePeriod q y u) = periodRest q hfit u := by
  funext p
  change writePeriod q y u p.val.1 p.val.2 = u p.val.1 p.val.2
  rw [writePeriod, dite_eq_right]
  exact fun h => p.prop ((mem_periodSupport_iff q hfit p.val).mpr h)

/-- A field is determined by its marked word and all its other coordinates. -/
def periodSplit (hq : Set.InjOn q (↑(s.image Prod.fst))) :
    (T → Bits n) ≃ Row s × ({p : T × Fin n // p ∉ periodSupport q hfit} → Bool) :=
  Equiv.ofBijective (fun u => (periodRead q hfit u, periodRest q hfit u)) (by
    constructor
    · intro u v h
      funext i k
      by_cases hp : (i, k) ∈ periodSupport q hfit
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
        have he : u (periodAddress q hfit j).1 (periodAddress q hfit j).2 =
            v (periodAddress q hfit j).1 (periodAddress q hfit j).2 :=
          congrFun (congrArg Prod.fst h) j
        rw [hj] at he
        exact he
      · exact congrFun (congrArg Prod.snd h) ⟨(i, k), hp⟩
    · intro z
      let blank (i : T) (k : Fin n) :=
        if hp : (i, k) ∉ periodSupport q hfit then z.2 ⟨(i, k), hp⟩ else false
      refine ⟨writePeriod q z.1 blank, Prod.ext (periodRead_write q hfit hq z.1 blank) ?_⟩
      change periodRest q hfit (writePeriod q z.1 blank) = z.2
      rw [periodRest_write]
      funext p
      exact dite_eq_left p.prop)

theorem eq_writePeriod_iff (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (y : Row s) (u v : T → Bits n) :
    v = writePeriod q y u ↔ periodRead q hfit v = y ∧ periodRest q hfit v = periodRest q hfit u := by
  constructor
  · rintro rfl
    exact ⟨periodRead_write q hfit hq y u, periodRest_write q hfit y u⟩
  · rintro ⟨hr, hs⟩
    apply (periodSplit q hfit hq).injective
    exact Prod.ext (hr.trans (periodRead_write q hfit hq y u).symm)
      (hs.trans (periodRest_write q hfit y u).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
