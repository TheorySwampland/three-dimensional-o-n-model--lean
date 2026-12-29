module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site

/-! # Read a transverse mark after exchanging the transfer and cut axes -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Transverse

variable {n : ℕ} {B d : ℕ+}

def sidePose (M : Transverse n B) (side : Bool) : Pose :=
  if side then M.pose.mirrorX else M.pose

def sideProbe (M : Transverse n B) (side : Bool) : Probe n :=
  if side then M.probe.conjugate else M.probe

/-- A probe is one of the ordinary transfer marks after exchanging axes.
The reflected half uses its conjugate and its spatial reflection. -/
theorem mark_read (M : Transverse n B) (h : ℕ) (hh : 0 < h) (side : Bool)
    (hpos : ∀ z ∈ M.probe.region, 2 ≤ M.pose.atSite z 0 ∧ M.pose.atSite z 0 ≤ (h:ℤ)-2)
    (hq : Set.InjOn ((M.sidePose side).reduce (height h hh) d) ↑(M.sideProbe side).region)
    (x : ZMod (2*h) → Flat.Layer n B d) :
    ((M.sideProbe side).mark (M.sidePose side) (height h hh) d hq M.rev).read
        (Flat.swapPath x M.cut) (Flat.swapPath x (M.cut+1)) =
      if side then star (M.value h (fun j => x (-(j.val : ZMod (2*h)))))
      else M.value h (fun j => x j.val) := by
  let x' : ZMod (height h hh).val → Flat.Layer n B d := x
  let a (c : ZMod B.val) z := Flat.swapPath x' c
    ((M.sidePose side).reduce (height h hh) d z)
  let y : Fin (h+1) → Flat.Layer n B d :=
    if side then (fun j => x (-(j.val : ZMod (2*h)))) else (fun j => x j.val)
  have ha (c : ZMod B.val) (z : UniqueCFT.Entropy.Sweep.Site) (hz : z ∈ M.probe.region) :
      a c z = M.column h y c z := by
    have hz' := hpos z hz
    have hcast : ((Angular.cellIndex h (M.pose.atSite z 0)).val : ZMod (height h hh).val) =
        (M.pose.atSite z 0 : ZMod (height h hh).val) := by
      rw [Angular.cellIndex_val (by omega), ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    cases side
    · change Flat.swapPath x' c (M.pose.reduce (height h hh) d z) =
        x' (Angular.cellIndex h (M.pose.atSite z 0)).val (c, (M.pose.atSite z 1 : ZMod d.val))
      rw [Flat.swapPath_apply, Pose.reduce_apply]
      rw [hcast]
    · change Flat.swapPath x' c (M.pose.mirrorX.reduce (height h hh) d z) =
        x' (-(↑(Angular.cellIndex h (M.pose.atSite z 0)).val : ZMod (height h hh).val))
          (c, (M.pose.atSite z 1 : ZMod d.val))
      rw [Flat.swapPath_apply, Pose.reduce_mirrorX, Pose.reduce_apply]
      rw [hcast]
  have hread (c e : ZMod B.val) :
      M.probe.read (a c) (a e) = M.probe.read (M.column h y c) (M.column h y e) :=
    M.probe.read_congr (ha c) (fun z hz => ha e z (M.probe.sites_subset_region hz))
  have hside (c e : ZMod B.val) :
      (M.sideProbe side).read (a c) (a e) =
        if side then star (M.probe.read (M.column h y c) (M.column h y e))
        else M.probe.read (M.column h y c) (M.column h y e) := by
    cases side <;> simp [sideProbe, Probe.read_conjugate, hread]
  rw [Probe.mark_read]
  change (if M.rev then (M.sideProbe side).read (a (M.cut+1)) (a M.cut)
    else (M.sideProbe side).read (a M.cut) (a (M.cut+1))) = _
  rw [hside, hside]
  cases side <;> cases hr : M.rev <;> simp [y, value, hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate.Transverse
end
