module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Displaced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Price
import Mathlib.Tactic.Abel

/-! Split the box enlargement error into the tail of the smaller input and two predictions of the same residual. The extension uses exactly the recursion on the original box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Enlarge

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor (BoundedJet reverse_projection)
open Actual.Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Actual.Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Fold.Potential.Posterior (crop projection)
open Actual.Ancestor.Marginal.Grade (quotient mean)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {M N n k r s i z t m L P : ℕ} {K : Channel (width m) A} {κ r₀ : ℝ}
    {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ}
    {S : ℕ → ℕ} {Y : Fields X q} {F : Laws A X S} {x : X}
    {g : Word A n → Direction} {f : Word A M → Direction}
    {G : ℕ → Word A M → Direction} {D E : ℝ}

theorem step (he : Ancestor.Spatial.Evolves hc hκ hq Y F s x z t G)
    (hi : i < t) :
    G (i+1) = Fold.Potential.Posterior.reverse hκ hq hc Y F s x (z+i) (le_refl M) (G i) :=
  (he i hi).trans (reverse_projection hc (positive (hq s (z+i)) hκ)
    (point hκ (hq s) (Y s x) (F s x) (z+i)) (le_refl M) (G i))

theorem subtract (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hc : Meet.Mixing.Interior K) (Y : Fields X q) (F : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ) (h : n ≤ M) (hM : M ≤ N) :
    Fold.Potential.Posterior.reverse hκ hq hc Y F s x i hM (f - crop h g) =
      Fold.Potential.Posterior.reverse hκ hq hc Y F s x i hM f -
        Fold.Potential.Posterior.reverse hκ hq hc Y F s x i (h.trans hM) g := by
  funext y
  simp only [Fold.Potential.Posterior.reverse,projection,quotient,mean,crop,Pi.sub_apply,
    Function.comp_apply,mul_sub,smul_sub,Finset.sum_sub_distrib,sub_mul]
  rfl

open Fold.Potential.Posterior.Paid (norm_add)
open Actual.Reverse (normAt_sub)
local notation "A₀" => Fold.Potential.Posterior.reverse hκ hq hc Y F s x i
local notation "E₀" => Fold.Potential.Posterior.Envelope (q s (i+1)) k r

theorem split (hr : 0 < r) (h : n ≤ M) (hM : M ≤ N)
    (h₁ : E₀ D (A₀ hM (f - crop h g)))
    (h₂ : E₀ D (A₀ (le_refl M) (f - crop h g)))
    (h₃ : E₀ E (A₀ (h.trans hM) g - crop hM (A₀ h g))) :
    E₀ (D+D+E) (A₀ hM f - crop hM (A₀ (le_refl M) f)) := by
  rw [subtract] at h₁ h₂
  have h₂' := h₂.lifted hM
  have he : A₀ hM f - crop hM (A₀ (le_refl M) f) =
      (A₀ hM f - A₀ (h.trans hM) g) - crop hM (A₀ (le_refl M) f - A₀ h g) +
        (A₀ (h.trans hM) g - crop hM (A₀ h g)) := by
    funext y
    simp only [Pi.sub_apply,Pi.add_apply,crop,Function.comp_apply]
    abel
  rw [he]
  intro j hj
  refine le_trans (norm_add _ hr _ _) (add_le_add ?_ (h₃ j hj))
  exact (normAt_sub _ hr _ _).trans (add_le_add (h₁ j hj) (h₂' j hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Enlarge
end
