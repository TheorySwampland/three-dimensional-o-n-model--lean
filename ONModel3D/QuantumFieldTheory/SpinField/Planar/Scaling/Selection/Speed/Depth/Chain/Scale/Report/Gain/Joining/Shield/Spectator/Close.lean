module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State

/-! Conclude the same printed value from the limits of the free words and the right inverse relation at each wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open QFTInfra.Foundation (Point Config radius)
open Critical Filter Network
open Network.Diagram (Shape Data Leg Branch Chain size first)
open Cut (Atom label)
open scoped Topology Classical
variable
    {s : Shape} {x : Data s} {B : ℕ} {A Δ ε : ℝ} {R τ : Spacing} {t : ℕ → ℝ}
open Network.Flow Network.Flow.Mark
variable
  {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {T : ℝ}

open Mark.Book (key)
variable {κ : Type} [Fintype κ] {F : Frame κ}
    {b : Book κ} {D : Module.End ℝ (κ → ℝ)}


theorem close_limit [DecidableEq κ] (he : F.ends = b.ends)
    (hd : ∀ y, gram F L (D y) = y) (hc : Similar L)
    (hF : Fit F) {X : Family → ℝ} (hX : b.Printed L D F X)
    {w : Family} (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w)
    {u : ℕ → Multiset (Atom (form (kinds w))) → ℝ}
    (hu : Consequent b L F.ratio (Mark.Tree.data w) u)
    {v : ℕ → Cut.Key (form (kinds w)) κ → ℝ}
    (h : ∀ i : Chain (form (kinds w)), ∀ j < (form (kinds w)).2.2 i + 1,
      ∀ᶠ n in atTop, ((b.scheme (form (kinds w))).wall i j).matrix (RingHom.id ℝ) (u n) *
      Matrix.of (fun k l => v n (i,j,k,l)) = 1) :
    Tendsto (fun n => (b.code F w).finish (RingHom.id ℝ) (Sum.elim (u n) (v n)))
      atTop (𝓝 (X w)) := by
  obtain ⟨ε,hm⟩ := margin b.inner b.outer
  have hx : Diagram.Valid F.protect F.ratio.val (Mark.Tree.data w) :=
    valid_draw hF.one F.ratio_ge hF.ratio (P := kinds w) (fun _ => rfl) hw
  have hg := hm.program b.base hx (Mark.Book.bound hF) hF.ratio b.small
  rw [hX w hw ht]
  refine program_limit (b.code F w) hg ?_
  rintro (y|⟨i,j,k,l⟩) hy
  · exact hu hm.positive.le hy
  exact key_limit hu he hd hc (v := v) i j hy (h i j hy) k l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
