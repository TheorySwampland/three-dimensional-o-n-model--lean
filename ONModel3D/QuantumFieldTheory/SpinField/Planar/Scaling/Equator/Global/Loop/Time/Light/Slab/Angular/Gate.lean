module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Read.Code

/-! # A rotation gate acts by writing bits on canonical angular words -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy
open Equator.Plane (Bit digit place word)
open Equator.Plane.Bridge (Row hit hit_iff code_embedding)
open Recovery.Plane.Sheet.Mirror (Gate)

variable {n : ℕ} {s : Finset Bit}

/-- Write a row into the word at its marked sites and leave the other bits unchanged. -/
def write (y : Row s) (r : Sweep.Site → Bits n) (v : Sweep.Site) (k : Fin n) : Bool :=
  if h : (v, k.val) ∈ s then y ⟨(v, k.val), h⟩ else r v k

variable {x y : Row s} {σ : SpinConfiguration 2}

/-- On its source row, a gate replaces the prescribed bits and fixes all other bits. -/
theorem word_change (B : Gate x y) (hx : σ ∈ hit x) (j : Bit) :
    word (B.change σ) j = if h : j ∈ s then y ⟨j, h⟩ else word σ j := by
  by_cases hj : j ∈ s
  · rw [dite_eq_left hj]
    exact hit_iff.mp ((B.hit_change σ).mpr hx) ⟨j, hj⟩
  · rw [dite_eq_right hj]
    let z : Row ({j} : Finset Bit) := fun i => word σ i
    have hz : σ ∈ hit z := hit_iff.mpr fun _ => rfl
    have hdis : Disjoint s ({j} : Finset Bit) := by simpa using hj
    have hc : B.change σ ∈ hit y ∩ hit z := (B.sends hdis z σ).mpr ⟨hx, hz⟩
    exact hit_iff.mp hc.2 ⟨j, Finset.mem_singleton_self j⟩

/-- A gate on a terminating binary field is exactly the corresponding finite write. -/
theorem change_canonical (B : Gate x y) (hfit : ∀ j ∈ s, j.2 < n) (hx : σ ∈ hit x)
    {r : Sweep.Site → Bits n} (hd : ∀ v, σ (place v) = canonical n (r v)) (v : Sweep.Site) :
    B.change σ (place v) = canonical n (write y r v) := by
  apply code_embedding.injective
  funext k
  change word (B.change σ) (v, k) = digit k (canonical n (write y r v))
  by_cases hk : k < n
  · have hread := congrFun (read_canonical (write y r v)) ⟨k, hk⟩
    change digit k (canonical n (write y r v)) = write y r v ⟨k, hk⟩ at hread
    rw [hread, word_change B hx, write]
    split
    · rfl
    · change digit k (σ (place v)) = r v ⟨k, hk⟩
      rw [hd v]
      exact congrFun (read_canonical (r v)) ⟨k, hk⟩
  · have hks : (v, k) ∉ s := fun h => hk (hfit _ h)
    rw [canonical_tail _ k (Nat.le_of_not_gt hk), word_change B hx, dite_eq_right hks]
    change digit k (σ (place v)) = false
    rw [hd v, canonical_tail _ k (Nat.le_of_not_gt hk)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
