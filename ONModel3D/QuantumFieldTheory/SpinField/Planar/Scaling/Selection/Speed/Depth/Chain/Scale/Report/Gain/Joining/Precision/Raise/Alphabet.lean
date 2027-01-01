module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Apply

/-! Use the canonical decidable equality of a concrete finite alphabet when applying a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open UniqueCFT.Report (Law)
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    (M : Finset I) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L R : J → I → Law A) (P : J → E)

private abbrev letters (I A : Type) [Fintype I] [Fintype A] : Fintype (I → A) :=
  inferInstance

variable [iA : Fintype (I → A)]

theorem alphabet_zero (h : M.Nonempty) : ∑ y, applyRows M L R P y = 0 := by
  rw [Subsingleton.elim iA (letters I A)]
  exact apply_zero M L R P h

theorem alphabet_total : ∑ y, applyRows ∅ L R P y = ∑ j, P j := by
  rw [Subsingleton.elim iA (letters I A)]
  exact apply_total L R P

theorem alphabet_cost (hf : ∀ j, ∀ i ∈ M, ∑ a, |(L j i).mass a - (R j i).mass a| ≤ K) :
    Activity.size (applyRows M L R P) ≤ K^M.card * Activity.size P := by
  rw [Subsingleton.elim iA (letters I A)]
  exact apply_cost M L R P hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
