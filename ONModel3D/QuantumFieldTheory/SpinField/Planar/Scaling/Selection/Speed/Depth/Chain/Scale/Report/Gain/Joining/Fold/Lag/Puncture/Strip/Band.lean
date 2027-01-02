module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Strips
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.ExperimentLaw

/-! Keep the entire measured annulus. A movable strip of one quarter of its height carries all deletions used in the separation proof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Layer.Band.Tree (combine extent)
open Magnetic.Word.Screen (Band)
open scoped Classical

structure Strip (H : ℕ) where
  radius : ℕ
  left : H/2 ≤ radius + (H/4)/2
  right : radius + H/4 ≤ H

namespace Strip

variable {H k : ℕ} (D : Strip H)

def band : Band := ⟨D.radius,H/4⟩

def inner := D.radius + (H/4)/2

def outer := D.radius + H/4

def inset (H : ℕ) : Strip H := ⟨H/2-H/8,by omega,by omega⟩

def outset (H : ℕ) : Strip H := ⟨H-H/4,by omega,by omega⟩

theorem inner_le : D.inner ≤ D.outer := Nat.add_le_add_left (Nat.div_le_self _ _) _

theorem low (i : Fin (k+1)) : D.inner ≤ D.band.low i :=
  Nat.add_le_add_left (Cross.low_le ..) _

theorem high (i : Fin (k+1)) : D.band.high i ≤ D.outer := D.band.high_le i

theorem inside (i : Fin (k+1)) : D.band.high i ≤ H := (D.high i).trans D.right

theorem gap (k : ℕ) : Band.gap k D.band = Cross.gap (4*k+3) H := by
  change H/4/(4*(k+1)) = H/(4*(4*k+3+1))
  rw [Nat.div_div_eq_div_mul,show 4*(4*(k+1)) = 4*(4*k+3+1) by omega]

theorem width_eq (i : Fin (k+1)) : D.band.low i + Band.gap k D.band = D.band.high i := by
  simp only [Band.low,Band.high,Band.gap,Cross.high,add_assoc]

theorem contains (i : Fin (k+1)) : D.band.low i ≤ D.band.high i := by
  rw [← D.width_eq i]
  exact Nat.le_add_right ..

theorem overlap (h : 16 ≤ H) : (inset H).outer + H/8 ≤ (outset H).inner := by
  simp only [inset,outset,inner,outer]
  omega

variable {A I J : Type} [Fintype I] [Fintype J] {S : Finset Site}

structure Sides (D : Strip H) (m t : ℕ) (u : Site)
    (F : (↥S → A) → I → ℝ) (G : (↥S → A) → J → ℝ) : Prop where
  left : Survey.privateLaw F
  right : Survey.privateLaw G
  inside : ∀ y z, (∀ i : ↥S, i.val - center 0 (extent m t) u ∈
    box (combine D.inner (extent m t)) → y i = z i) → F y = F z
  outside : ∀ y z, (∀ i : ↥S, i.val - center 0 (extent m t) u ∉
    box (combine D.outer (extent m t)) → y i = z i) → G y = G z

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
