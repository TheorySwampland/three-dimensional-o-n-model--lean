module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Project

/-! The registered finite-group average preserves the rotation sector at every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Register (Packet Isolated Alone)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {D E : Finset (Finset Site)} {H δ q : ℝ} {a : ℕ}

open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Activity)

namespace Draw
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q₀ : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q₀ Δ p)]
    (X₀ : Supply κ Q₀ Δ p d u η)
    (G : Acceleration.Cluster.Scheme X₀.F u r H δ m a)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

theorem advance_balanced (t : ℝ) (x : Activity X₀.F u r)
    (hx : x ∈ Bundle.homogeneous X₀.F u r (q^2))
    (hb : Balanced η (q^2) x)
    (hc : ∀ v, Fixed η v → Fixed η (X₀.arc n (curve t) v)) :
    Balanced η (q^2) (advance X₀ G hp curve t x) := by
  rw [advance,Multi.substitute,Bundle.prepare,Bundle.duplicate_apply]
  apply Seed.expansion
  intro l g X Y e hn
  subst Y
  let y : Bundle.Pair X₀.F u r := (x,Bundle.repeatAlong id (X₀.arc n (curve t)) x.1)
  have he : Corresponds η g q y y :=
    corresponding (x := y) hb (fun i => hc _ (hb.project hx i))
      (Bundle.flat_repeat id _ _ (Bundle.homogeneous_project _ hx)) g
  exact paired_coefficient G he hp hn l

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
