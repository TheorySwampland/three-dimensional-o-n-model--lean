module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Seed

/-! Use the actual tagged bit as the magnetic seed. The test is
supported on one letter. Its coefficient is measured in the same
physical ball as the field projection used by the calibrated interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Critical Reference MeasureTheory Filter
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Chain.Lookup.Symmetry.Interval.Leg
open Meet.Restart.Tagged (reader)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)
open scoped Topology

variable {A : Type} [Fintype A] {Q : FieldLaw 2} {Δ : ℝ}
    {P W : Reader (A × Tag.Bits)} {ψ : RealTest}

open Meet.Reading
open Meet.Restart.Layer (supported_regular)
open Selection.Return.Local
open Reference.LocalTest (regular)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Recovery.Letter.Restart.Symmetry (Signed)
open scoped Classical

def center : ↥(box 0) := ⟨0,by rw [mem_box_norm,norm_zero,Nat.cast_zero]⟩

theorem unique_center (i : ↥(box 0)) : i = center := by
  apply Subtype.ext
  have hh := mem_box_norm.mp i.property
  rw [Nat.cast_zero] at hh
  exact norm_le_zero_iff.mp hh

def tag (i : Fin 2) (x : ↥(box 0) → A × Tag.Bits) : ℝ :=
  Tag.mark i (x center)

theorem mean_tag (W : Reader (A × Tag.Bits)) (i : Fin 2) : mean W 0 (tag i) = marker W i := by
  let e : (↥(box 0) → A × Tag.Bits) ≃ (A × Tag.Bits) :=
    ⟨fun x => x center,fun b _ => b,fun x => funext fun j => congrArg x (unique_center j).symm,
      fun _ => rfl⟩
  funext ω
  rw [mean,marker,Law.mean,← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [probability,Fintype.prod_eq_single center (fun j hj => (hj (unique_center j)).elim)]
  change Tag.mark i (x center) * (W.sensor.read ω 0).mass (x center) =
    (W.law ω).mass (x center) * Tag.mark i (x center)
  rw [Letter.Packet.Field.origin,mul_comm]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} (v : Model Q Δ m (A × Tag.Bits)) {φ : Group3 →* Equiv.Perm A}

def touch (i : Fin 2) : regular v.fixed :=
  ⟨_,supported_regular v.fixed (N := 0+1)
    ((Orbit.source v.fixed).localize_expand (T := box 0) (Finset.Subset.refl _) (tag i))⟩

theorem touch_turn (h : v.U.letter = bits φ) (g : Group3) (i : Fin 2) :
    v.U.onTest v.fixed g (touch v i) = g.2.sign i • touch v (g.2.perm i) := by
  apply Subtype.ext
  rw [Low.onTest v (x := touch v i) (f := tag i) rfl]
  change (Hilbert.tests v.q).expand _ (tag i ∘ v.U.pattern g 0) =
    g.2.sign i • (Hilbert.tests v.q).expand _ (tag (g.2.perm i))
  simp only [Tests.expand,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul]
  have he : tag i (v.U.pattern g 0 x) = g.2.sign i * tag (g.2.perm i) x := by
    rw [tag,Meet.Restart.Layer.Cubic.pattern,unique_center (v.U.index g 0 center),h]
    exact Recovery.Letter.Restart.Symmetry.mark (φ g) g.2 i _
  rw [Function.comp_apply,he]

private theorem local_marker_read {r : Spacing} {H : Field 2 → ℝ} (h : Annulus.Local r H)
    (hr : r = ball) (i : Fin 2) (he : H = marker v.W i) :
    h.read v.system = Chain.Lookup.Symmetry.Interval.Leg.read v.system (vector Q v.W i) := by
  subst r
  subst H
  exact (local_read v.system h).symm

theorem touch_read (i : Fin 2) :
    Letter.Period.Magnetic.Short.Spin.read v i (touch v i) = entry v.system v.W i i := by
  have hr : Model.ball 0 = ball := by
    apply Subtype.ext
    simp [Model.ball,ball]
  rw [Letter.Period.Magnetic.Short.Spin.read,
    Band.read_cylinder v _ (x := touch v i) (f := tag i) rfl,
    local_marker_read v (v.cylinder (tag i)) hr i (mean_tag v.W i),hr,entry,amplitude_eq]
  rfl

def physical (h : v.U.letter = bits φ) (hp : 0 < entry v.system v.W 0 0) :
    Letter.Period.Magnetic.Short.Spin.Seed v where
  test i := (entry v.system v.W 0 0)⁻¹ • touch v i
  unit := by
    rw [map_smul,smul_eq_mul,touch_read,inv_mul_cancel₀ hp.ne']
  odd := by
    rw [map_smul,touch_turn v h]
    simp [Annulus.Symmetry.halfTurn,Signed.sign]
    rw [show (-1:ℝ) • touch v 0 = -touch v 0 from neg_one_smul ℝ (touch v 0),smul_neg]
  negative := by
    rw [map_smul,touch_turn v h]
    simp [Letter.Period.Magnetic.Short.Spin.reflect,Signed.sign]
    rw [show (-1:ℝ) • touch v 0 = -touch v 0 from neg_one_smul ℝ (touch v 0),smul_neg]
  second := by
    rw [map_smul,touch_turn v h]
    simp [Letter.Period.Magnetic.Short.Spin.exchange,Signed.sign]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
