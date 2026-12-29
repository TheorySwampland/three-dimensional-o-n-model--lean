module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Slanted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Around.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Drift.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Cell
import Mathlib.Tactic.Linarith

/-! # Aligning the repeated angled readings in ordinary time -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

open UniqueCFT.Entropy
open Slab.Tilt (Layer rot rowShift shear halfMap drift drifting)
open Angular (cellIndex)
namespace Slanted


variable {n : ℕ} (E : Slanted n) (T b : ℕ+) (h : ℕ) (τ : ℤ)

/-- Read one end of the space-time edge inside the angled plate. -/
def column (x : Fin (h+1) → Layer n T b) (j : ℤ) (z : Sweep.Site) : Angular.Bits n :=
  x (cellIndex h (E.pose.atSite z 0+j)) (rowShift T (-(E.center T τ+j)))
    (rowShift b (E.pose.atSite z 1))

def observe (x : Fin (h+1) → Layer n T b) : ℂ :=
  let u := E.column T b h τ x 0
  let v := E.column T b h τ x 1
  if E.rev then E.probe.read v u else E.probe.read u v

/-- Ordinary paths indexed by the drifting horizontal coordinate. -/
abbrev FullPath (n : ℕ) (T b : ℕ+) := ZMod T.val → Flat.Layer n (wide T) b

variable {h T b}

/-- In a cut extending from time a, undo the drift of x by one step
per elapsed layer before reading an ordinary plate. -/
def frame (x : FullPath n T b) (a : ℤ) (h : ℕ) : Fin (h+1) → Flat.Layer n (wide T) b :=
  fun i => drift n (wide T) b i.val (read x a h i)

theorem cell_cast {u : ℤ} (hu : 0 ≤ u) (hh : u ≤ h) :
    ((cellIndex h u).val : ℤ) = u := by
  rw [Angular.cellIndex_val hh,Int.toNat_of_nonneg hu]

theorem frame_apply (x : FullPath n T b) (a : ℤ) {u : ℤ} (hu : 0 ≤ u) (hh : u ≤ h)
    (s : ZMod (wide T).val) (y : ZMod b.val) :
    frame x a h (cellIndex h u) (s,y) = x (((a+u:ℤ):ZMod T.val)) (s+(u:ZMod (wide T).val),y) := by
  rw [frame,Tilt.drift_apply,read,Prod.mk_add_mk,add_zero,Int.cast_add,cell_cast hu hh]
  rw [← Int.cast_natCast,cell_cast hu hh]

theorem shear_rot (x : FullPath n T b) (s : ZMod (wide T).val) (u t y : ℤ) :
    rot n T b u (shear n T (wide T) b x s) (rowShift T (-t)) (rowShift b y) =
      x (((t+u:ℤ):ZMod T.val)) (s,(y:ZMod b.val)) := by
  rw [Tilt.rot_apply,Tilt.shear_apply]
  simp only [rowShift,map_sub,RingEquiv.apply_symm_apply,Int.cast_neg,Int.cast_add]
  rw [neg_sub,sub_neg_eq_add,add_comm]

def ordinaryStart (τ : ℤ) (h R k : ℕ) : ℤ := τ + (k:ℤ)*h - 3*R
def transverseStart (τ : ℤ) (h R k : ℕ) : ℤ := τ + (k:ℤ)*h + 4*R

/-- Index k runs through the ordinary time blocks. Rows from the late
slot are moved by a half turn to reach the corresponding block. -/
structure Aligned (T : ℕ+) (h i k : ℕ) : Prop where
  time : ((E.center T τ + (i:ℤ)*h : ℤ) : ZMod T.val) =
    ((τ+(k:ℤ)*h+E.lag : ℤ) : ZMod T.val)
  space : ((2*(i:ℤ)*h : ℤ) : ZMod (wide T).val) =
    ((2*(k:ℤ)*h - E.offset T : ℤ) : ZMod (wide T).val)

theorem align {p : ℕ} (hp : 0 < p) (he : Even p) (hlen : p*h = T.val) :
    ∃ e : Equiv.Perm (Fin p), ∀ i, E.Aligned τ T h i.val (e i).val := by
  by_cases hl : E.late
  · let : NeZero p := ⟨hp.ne'⟩
    let v : Fin p := ⟨p/2,by omega⟩
    refine ⟨Equiv.addRight v, fun i => ?_⟩
    let k := (i.val+p/2)%p
    let q := (i.val+p/2)/p
    have hk : i.val+p/2 = k+p*q := (Nat.mod_add_div _ _).symm
    have hp₂ : 2*(p/2) = p := by obtain ⟨u,hu⟩ := he; omega
    have ht : T.val/2 = p/2*h := by
      have ha : 2*(p/2*h) = T.val := by rw [← mul_assoc,hp₂,hlen]
      omega
    have ht' : 2*(T.val/2) = T.val := by rw [ht,← mul_assoc,hp₂,hlen]
    have hh : i.val*h+T.val/2 = k*h+q*T.val := by
      rw [ht,← Nat.add_mul,hk,Nat.add_mul,mul_comm p q,mul_assoc q p h,hlen]
    have h₁ : τ+((T.val/2:ℕ):ℤ)+E.lag+(i.val:ℤ)*h =
        τ+(k:ℤ)*h+E.lag+q*(T.val:ℤ) := by
      have hs : (i.val:ℤ)*h + ((T.val/2:ℕ):ℤ) = (k:ℤ)*h + q*(T.val:ℤ) := by
        exact_mod_cast hh
      omega
    have h₂ : 2*(i.val:ℤ)*h =
        2*(k:ℤ)*h-(T.val:ℤ)+q*((wide T).val:ℤ) := by
      have hs : (i.val:ℤ)*h + ((T.val/2:ℕ):ℤ) = (k:ℤ)*h + q*(T.val:ℤ) := by
        exact_mod_cast hh
      change _ = 2*(k:ℤ)*h-(T.val:ℤ)+q*((2*T.val:ℕ):ℤ)
      push_cast
      have hu : 2*((T.val/2:ℕ):ℤ) = T.val := by exact_mod_cast ht'
      linarith only [hs,hu]
    have hk' : (Equiv.addRight v i).val = k := Fin.val_add i v
    constructor
    · rw [center,ite_eq_left hl,hk',h₁]
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,add_zero]
    · rw [offset,ite_eq_left hl,hk',h₂]
      simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,add_zero]
  · refine ⟨Equiv.refl _,fun i => ?_⟩
    constructor
    · rw [center,ite_eq_right hl,add_zero,Equiv.refl_apply,add_right_comm τ E.lag]
    · rw [offset,ite_eq_right hl,sub_zero,Equiv.refl_apply]

end Slanted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
