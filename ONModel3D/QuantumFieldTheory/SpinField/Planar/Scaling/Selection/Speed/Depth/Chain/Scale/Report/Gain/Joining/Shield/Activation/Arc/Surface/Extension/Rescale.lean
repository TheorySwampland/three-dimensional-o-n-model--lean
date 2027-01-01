module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Tiny
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sample

/-! The real magnetic reading of a separated family is recovered from a legal plain word on the period lattice. Only the dimension and the leg units enter the conversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Scaling.Selection.Letter.Period.Magnetic.Short (locations units)
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Network.Flow.Joint.Detect (tiny tiny_legal lattice)
open Critical (Spacing)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_single)

variable {b : Book κ} {C A : ℝ} {w : Flow.Family}

local notation "S" => Grade.Sample t b η C A Δ

def correction (d : Curve r) (w : Flow.Family) (a : Spacing) : Curve r :=
  units (fun y => power (y/a.val) d) w

theorem read_correction (d : Curve r) (w : Flow.Family) (a : Spacing) (x : ℝ) :
    read x (correction d w a) * units (fun y => y^(read x d)) (tiny w a) =
      units (fun y => y^(read x d)) w := by
  unfold correction units
  rw [map_prod]
  change (∏ i, read x (power ((w.2 i).first/a.val) d)) *
    (∏ _ : Fin w.1, a.val^(read x d)) = _
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi := (w.2 i).first_pos
  rw [read_power (div_pos hi a.property),Real.div_rpow hi.le a.property.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos a.property _).ne']

theorem rescale (p : S) (d : Curve r) (hd : read x d = p.δ)
    (h : Function.Injective (locations w)) (a : Spacing) :
    read x (correction d w a) * moment p.L (tiny w a) = moment p.L w := by
  have ht : Function.Injective (locations (tiny w a)) := h
  have hu := read_correction d w a x
  rw [hd] at hu
  rw [Grade.Sample.L,Grade.law_entry p.data.conformal,Grade.law_entry p.data.conformal,
    ite_eq_left h,ite_eq_left ht,← mul_assoc,hu]
  rfl

def sizeIndex (F : Frame κ) (h : Function.Injective (locations w)) : ℕ :=
  (tiny_legal F h).exists.choose

theorem plain_read (hf : Fit F) (p : S) (h : Function.Injective (locations w)) :
    t.actual η p.x (tiny w (F.finer (sizeIndex F h))) =
      moment p.L (tiny w (F.finer (sizeIndex F h))) := by
  let v := tiny w (F.finer (sizeIndex F h))
  have hv : Legal F.protect F.ratio.val v.2 := (tiny_legal F h).exists.choose_spec
  have ht : F.Tuned v := fun _ => Slot.tuned_of_power F (lattice F _)
  have he := b.state_eq p.L p.D p.printed hv ht
  rw [b.plain p.L p.D hf hv (fun _ => rfl)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
