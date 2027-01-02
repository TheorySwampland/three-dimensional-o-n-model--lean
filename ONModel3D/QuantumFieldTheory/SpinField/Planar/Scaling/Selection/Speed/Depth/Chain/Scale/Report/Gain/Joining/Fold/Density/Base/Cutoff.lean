module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Position

/-! Choose the initial set of complete centers independently of the observable and its direction. Its extent and the support of each translated insertion fit the same displaced panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base

open Filter
open Actual.Ancestor.Horizon (enlarge)
open Actual.Ancestor.Shift.Scale (radius)
open Density.Transfer (extent)
open Scope (scale reach)
open Real (exp)

variable {j R S : ℕ → ℕ} {l : Filter ℕ}

def cutoff (j : ℕ → ℕ) (b m d s : ℕ) :=
  Scope.reach m (d*j s) (extent (b+4) (j s)) 0

theorem radius_eq (j : ℕ → ℕ) (b s : ℕ) :
    radius (scale j) b s = extent b (j s) := by
  rw [radius,Scope.exact_window,extent]

theorem fit (hW : Scope.Window l (scale j) R S) (b m d : ℕ) :
    ∃ L : ℕ, ∀ᶠ s in l, extent b (j s) ≤ cutoff j b m d s ∧
      cutoff j b m d s ≤ extent L (j s) ∧ cutoff j b m d s + j s^2 ≤ S s := by
  obtain ⟨L,_,hL⟩ := enlarge hW.live 0 (Scope.bound hW.live (b+4) m d)
  refine ⟨L,?_⟩
  filter_upwards [hL, Scope.span hW b m d 0 (show 1 ≤ (2:ℕ) by decide)] with s hs hspan
  have hroom := Scope.room_at hspan (le_refl 2) (Nat.zero_le _)
  have he : radius (scale j) (b+2) s ≤ radius (scale j) (b+4) s := by
    have := hspan.small
    omega
  have hl := hspan.origin.trans (he.trans (Scope.interval (Nat.zero_le (d*j s)) m _).1)
  have hr := hroom.2
  simp only [Scope.exact_window,radius_eq] at hs hl hr
  exact ⟨hl,(Nat.cast_le (α := ℝ)).mp (hs.trans (Nat.le_ceil _)),hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base
end
