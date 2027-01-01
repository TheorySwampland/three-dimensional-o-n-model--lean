module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Position

/-! A single moving detector determines the direction series for both consecutive rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Meet.Detection (signal)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Overlap (pushTest)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N k s : ℕ} {K : Channel (width m) A} {i : ℤ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {T : Base ℕ X (Test.Dual A)}

open Meet.Weight (actual)
open Shift.Scale (radius)
open Center (contraction)
variable [FiniteDimensional ℝ X]
    {a w J : ℕ → ℝ} {l : Filter ℕ} {j S R₀ : ℕ → ℕ}
    {F : Jet.Laws A X S} {D : Detector A X} {hc : Mixing.Interior K}

local notation "H" => measured_rows (Jet.row R₀ F)

theorem directional (ha : PositiveScale l a) (hR : Growth l (fun s => layer (R s)))
    (i : Position l a) (h : paired l a j hc D R₀ F)
    (d B M : ℕ) (hd : 0 < d) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      let t := Window.direction R i.val s
      let n := radius a B s
      ∀ f : Reverse.Test A n, (∀ y, |f y| ≤ 1) →
        |Window.evaluate (combine n m) (pushTest hc n f)
          ((H (j s)).terms.comp t d (fun _ => x)) -
         Window.evaluate n f
          (((H (j s+1)).terms.comp ((H (j s)).forward (D.pull K))).comp t d
            (fun _ => x))| ≤ a s^M := by
  obtain ⟨L,hL⟩ := Horizon.locate ha i
  obtain ⟨p,hp⟩ := receipt ha d M
  filter_upwards [h d B p,hp,Center.nodes ha hR d L,hL,ha.pos] with s hs ht hn hi hpos x hx t n f hf
  exact curved (T := t) (x := x) hd (Real.exp_pos _) (pow_nonneg hpos.le p) ht
    (hn _ hi x hx) _ _ _ _ fun q hq y hy => hs q hq y hy n le_rfl f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
