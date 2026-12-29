module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Marker.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site

/-! # The ordinary event and reflected-cell readings agree -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy
open Plate (Probe Pose Event)
open Chess (track atStep)
open Angular (cellIndex)

private theorem bit (i : ZMod 2) : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i

private theorem mirror_test (r : ZMod 2) : r.val % 2 = 0 ↔ r = 0 := by
  rcases bit r with h | h <;> subst r <;> decide

theorem Marks.reflected_read {n : ℕ} (P : Probe n) (i : Chess.Slot)
    (u v : Sweep.Site → Angular.Bits n) :
    (reflected P i).read u v =
      Chess.mirror i.1 (Chess.mirror i.2.1 (Chess.mirror i.2.2 (P.read u v))) := by
  simp only [Chess.mirror, mirror_test]
  unfold reflected
  split <;> split <;> split <;> simp [*, Probe.read_conjugate]

private theorem reverse_cast {L : ℕ} (hL : 0 < L) (r : ZMod 2) {u : ℤ} (hu : 0 ≤ u)
    (hv : u ≤ ((4*L-1:ℕ):ℤ)) :
    Chess.reverse r (cellIndex (4*L-1) u) = (markerCoordinate L r u : ZMod (markerPeriod L).val) := by
  let k := cellIndex (4*L-1) u
  have hk : (k.val:ℤ) = u := by rw [Angular.cellIndex_val hv, Int.toNat_of_nonneg hu]
  have hrev : (k.rev.val:ℤ) = 4*(L:ℤ)-1-u := by
    rw [Fin.val_rev]
    omega
  rcases bit r with hr | hr <;> subst r
  · rw [Chess.reverse, markerCoordinate, ite_eq_left (by decide : (0:ZMod 2).val % 2 = 0),
      ite_eq_left rfl, Chess.cell_cast]
    change (↑((4*L-1+1)*(0:ZMod 2).val+k.rev.val) : ZMod (markerPeriod L).val) = _
    rw [ZMod.val_zero, mul_zero, zero_add, ← Int.cast_natCast k.rev.val, hrev]
  · rw [Chess.reverse, markerCoordinate, ite_eq_right (by decide : ¬ (1:ZMod 2).val % 2 = 0),
      ite_eq_right (by decide : (1:ZMod 2) ≠ 0), Chess.cell_cast]
    change (↑((4*L-1+1)*(1:ZMod 2).val+k.val) : ZMod (markerPeriod L).val) = _
    rw [show (1:ZMod 2).val = 1 by decide, mul_one, ← Int.cast_natCast, Nat.cast_add, hk]
    exact congrArg (fun a : ℤ => (a : ZMod (markerPeriod L).val)) (by omega)

private theorem cell_read {n h : ℕ} (P : Probe n) (hp : P.bar = false) (a : Sweep.Site)
    (u v : Chess.Box (Angular.Bits n) h h) :
    Angular.cellRead h h n a P.M u v = P.read
      (fun z => u (cellIndex h (z 0+a 0)) (cellIndex h (z 1+a 1)))
      (fun z => v (cellIndex h (z 0+a 0)) (cellIndex h (z 1+a 1))) := by
  let q : Pose := ⟨Equiv.refl _, fun _ => false, a⟩
  have hq (z : Sweep.Site) : q.atSite z = z+a := rfl
  have hc := P.cellRead_translate q h h a hq u v
  simpa only [Probe.cellRead, hq, Pi.add_apply, hp, Bool.false_eq_true, ite_false] using hc.symm

private theorem local_lower {L : ℕ} (hL : 0 < L) (u : Chess.Slot → ℤ) (i : Mark) :
    let t := (((2*L-1:ℕ):ℤ)-2*(if i.2 then 0 else u i.1))
    (if i.1.2.2 = 0 then markerCoordinate L i.1.2.2 (t+1)
      else markerCoordinate L i.1.2.2 t) = markerTime L u i := by
  dsimp only [markerTime]
  split <;> simp only [markerCoordinate, *, ite_true, ite_false] <;> omega

private theorem local_upper {L : ℕ} (hL : 0 < L) (u : Chess.Slot → ℤ) (i : Mark) :
    let t := (((2*L-1:ℕ):ℤ)-2*(if i.2 then 0 else u i.1))
    (if i.1.2.2 = 0 then markerCoordinate L i.1.2.2 t
      else markerCoordinate L i.1.2.2 (t+1)) = markerTime L u i + 1 := by
  dsimp only [markerTime]
  split <;> simp only [markerCoordinate, *, ite_true, ite_false] <;> omega

/-- A single reflected mark is the same reading whether addressed by its
vertex positions in the cell or by its oriented ordinary time edge. -/
theorem Marks.event_read {n L m : ℕ} (M : Marks n) (hL : 100*m < L) (a : Sweep.Site)
    (u : Chess.Slot → ℤ) (hu : ∀ i, |u i| ≤ 100*(m:ℤ)) (i : Mark)
    (hP : (M.probe i.2).bar = false) (hC : Word.InCell (4*L-1) (4*L-1) a (M.probe i.2).s)
    (x : ZMod (markerPeriod L).val → Flat.Layer n (markerPeriod L) (markerPeriod L)) :
    (M.event L a u i).value x =
      let f (z : Chess.Box (Fin (4*L-1+1) → Angular.Bits n) (4*L-1) (4*L-1)) :=
        atStep (4*L-1) (Angular.cellRead (4*L-1) (4*L-1) n a (M.probe i.2).M)
          ((((2*L-1:ℕ):ℤ)-2*(if i.2 then 0 else u i.1)).toNat) (track z)
      Chess.value i.1 f (Chess.reindex n (markerPeriod L) (markerPeriod L) (markerPeriod L) x) := by
  let H := 4*L-1
  let T := markerPeriod L
  let P := M.probe i.2
  let t : ℤ := (((2*L-1:ℕ):ℤ)-2*(if i.2 then 0 else u i.1))
  have hL₀ : 0 < L := by omega
  have hδ : |if i.2 then (0:ℤ) else u i.1| ≤ 100*(m:ℤ) := by split <;> simp [hu]
  have ⟨hδ₀,hδ₁⟩ := abs_le.mp hδ
  have ht : 0 ≤ t ∧ t < H := by dsimp only [H, t]; omega
  let Q := markerPose L a i.1
  let y := Chess.reindex n T T T x
  let z := Chess.pick i.1 y
  let col (k : Fin (H+1)) (r : Sweep.Site) :=
    track z k (cellIndex H (r 0+a 0)) (cellIndex H (r 1+a 1))
  let row (t' : ℤ) := x (t' : ZMod T.val) ∘ Q.reduce T T
  have hcol (t' : ℤ) (ht₀ : 0 ≤ t') (ht₁ : t' ≤ H) (r : Sweep.Site) (hr : r ∈ P.region) :
      col (cellIndex H t') r = row (markerCoordinate L i.1.2.2 t') r := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hC r hr
    change x (Chess.reverse i.1.2.2 (cellIndex H t'))
        (Chess.reverse i.1.1 (cellIndex H (r 0+a 0)), Chess.reverse i.1.2.1 (cellIndex H (r 1+a 1))) =
      x (markerCoordinate L i.1.2.2 t' : ZMod T.val) (Q.reduce T T r)
    rw [reverse_cast hL₀ _ ht₀ ht₁, reverse_cast hL₀ _ h₀ h₁, reverse_cast hL₀ _ h₂ h₃]
    simp only [Q, Pose.reduce_apply, markerPose_x, markerPose_y]
  have hread :
      P.read (col (cellIndex H t)) (col (cellIndex H (t+1))) =
        P.read (row (markerCoordinate L i.1.2.2 t)) (row (markerCoordinate L i.1.2.2 (t+1))) :=
    P.read_congr (hcol t ht.1 ht.2.le)
      (fun r hr => hcol (t+1) (by omega) (by omega) r (P.sites_subset_region hr))
  have hstep : atStep H (Angular.cellRead H H n a P.M) t.toNat (track z) =
      P.read (col (cellIndex H t)) (col (cellIndex H (t+1))) := by
    let e : Fin H := ⟨t.toNat, by omega⟩
    have he₀ : e.castSucc = cellIndex H t := Fin.ext (Angular.cellIndex_val ht.2.le).symm
    have he₁ : e.succ = cellIndex H (t+1) := by
      apply Fin.ext
      rw [Angular.cellIndex_val (by omega)]
      change t.toNat+1 = (t+1).toNat
      omega
    change atStep H _ e.val (track z) = _
    rw [Chess.atStep_fin H _ e, he₀, he₁]
    exact cell_read P hP a _ _
  have hvalue : (M.event L a u i).value x =
      (Marks.reflected P i.1).read (row (markerCoordinate L i.1.2.2 t))
        (row (markerCoordinate L i.1.2.2 (t+1))) := by
    unfold Event.value Marks.event
    have hc : ((markerTime L u i : ZMod (markerPeriod L).val)+1) =
        ((markerTime L u i+1:ℤ):ZMod (markerPeriod L).val) := by rw [Int.cast_add, Int.cast_one]
    by_cases hi : i.1.2.2 = 0
    · have hlo := local_lower hL₀ u i
      have hup := local_upper hL₀ u i
      dsimp only at hlo hup
      simp only [hi, ite_true, decide_true, Q, row] at hlo hup ⊢
      rw [hc, ← hup, ← hlo]
    · have hlo := local_lower hL₀ u i
      have hup := local_upper hL₀ u i
      dsimp only at hlo hup
      simp only [hi, ite_false, decide_false, Bool.false_eq_true, Q, row] at hlo hup ⊢
      rw [hc, ← hup, ← hlo]
  rw [hvalue, reflected_read, ← hread, ← hstep]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
