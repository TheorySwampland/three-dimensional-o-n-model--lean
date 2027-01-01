module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Mask
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compare the exact one-hole mean and two-hole product with the same masks on both grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

namespace Pair

variable (h : Pair F G f g i B C H K r) {p q : Hole}
include h

theorem single (hu : 0 < u) (hp : F.Fits p u) (hq : G.Fits p u)
    (hc : Close F.ν i B r (F.site (F.blank u p.x f)) (G.site (G.blank u p.x g))) :
    Link (K*p.charge) (2*(r*(4*C))) (F.mean f (F.mask u p.x f p.value))
      (G.mean g (G.mask u p.x g p.value)) := by
  have he := h.link (I := {()}) (b₀ := fun _ => p)
    (h.first.blank F u p.x) (h.second.blank G u p.x)
    (Frame.blank_le h.first.nonneg F u p.x) (Frame.blank_le h.second.nonneg G u p.x) hc
    (fun _ _ => Source.Expansion.avoids hp hu f f)
    (fun _ _ => Source.Expansion.avoids hq hu g g)
    (fun _ _ _ _ hh => (hh (Subsingleton.elim ..)).elim)
  rw [show bundle (fun _ : Unit => p) {()} 1 = p.value by
    funext ξ; simp [bundle],charge,Finset.prod_singleton,
    ← Source.Expansion.remove h.left h.first.toCompactSource,
    ← Source.Expansion.remove h.right h.second.toCompactSource] at he
  exact he

theorem joint (hu : 0 < u) (hp : F.Fits p u) (hq : G.Fits p u)
    (hp' : F.Fits q u) (hq' : G.Fits q u)
    (hd : 10*(u+u) ≤ dist (F.position p.x) (F.position q.x))
    (he : 10*(u+u) ≤ dist (G.position p.x) (G.position q.x))
    (hl : 1 ≤ u*exp F.t)
    (hc : Close F.ν i B r (F.site (F.blank u q.x (F.blank u p.x f)))
      (G.site (G.blank u q.x (G.blank u p.x g)))) :
    Link (K*p.charge*(K*q.charge)) (2*(r*(4*C)))
      (F.mean f (F.mask u p.x f p.value * F.mask u q.x f q.value))
      (G.mean g (G.mask u p.x g p.value * G.mask u q.x g q.value)) := by
  have hj := (Source.Expansion.apart hp h.left hd hl hu).symm.mono_right (hp'.inside h.left)
  have hf := h.first.blank F u p.x
  have hg := h.second.blank G u p.x
  have hk := h.link (I := Finset.univ) (b₀ := ![p,q])
    (hf.blank F u q.x) (hg.blank G u q.x)
    ((Frame.blank_le hf.nonneg F u q.x).trans (Frame.blank_le h.first.nonneg F u p.x))
    ((Frame.blank_le hg.nonneg G u q.x).trans (Frame.blank_le h.second.nonneg G u p.x)) hc
    (by intro j _; fin_cases j
        · exact (Source.Expansion.avoids hp hu f f).blank _ _
        · exact Source.Expansion.avoids hp' hu _ _)
    (by intro j _; fin_cases j
        · exact (Source.Expansion.avoids hq hu g g).blank _ _
        · exact Source.Expansion.avoids hq' hu _ _)
    (by intro j _ k _ h₀; fin_cases j <;> fin_cases k <;> simp [hj,hj.symm] at h₀ ⊢)
  rw [show bundle ![p,q] Finset.univ 1 = p.value*q.value by
      funext ξ; simp [bundle,Fin.prod_univ_two],charge,Fin.prod_univ_two,
    ← Source.Expansion.remove_two h.left h.first.toCompactSource hu hu
      (by linarith only [hd,hu] : 4*u+4*u ≤ dist (F.position p.x) (F.position q.x)),
    ← Source.Expansion.remove_two h.right h.second.toCompactSource hu hu
      (by linarith only [he,hu] : 4*u+4*u ≤ dist (G.position p.x) (G.position q.x))] at hk
  exact hk

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
