module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Sample

/-! Recover ordinary words on the sampled arc directly from exchangeability and the common printing. No law for the unsampled values is needed. -/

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

open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}

local notation "S" => Grade.Raw t b η C A Δ

open Scaling.Selection.Letter.Period.Magnetic.Short (locations)
open Network.Flow.Joint.Detect (tiny tiny_legal lattice)

def Fits (Y : ℝ → Table.Map F.Tone) (D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ))
    (δ : ℝ → ℝ) (x : ℝ) (p : S) : Prop :=
  p.δ = δ x ∧ p.x = Y x ∧ p.D = (D x).toLinearMap

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem raw_scalar (hf : Fit F) (p : S) (hp : Fits Y D δ x p) (hx : |x| < r)
    (w : Flow.Family) : read x (e.scalarWord w) = moment p.L w := by
  by_cases h : Function.Injective (locations w)
  · let a := F.finer (sizeIndex F h)
    have hv : Legal F.protect F.ratio.val (tiny w a).2 := (tiny_legal F h).exists.choose_spec
    have ht : F.Tuned (tiny w a) := fun _ => Slot.tuned_of_power F (lattice F _)
    have he := b.state_eq p.L p.D p.printed hv ht
    rw [b.plain p.L p.D hf hv (fun _ => rfl)] at he
    change t.actual η p.x (tiny w a) = moment p.L (tiny w a) at he
    have hh : Function.Injective (locations (tiny w a)) := h
    have hu := read_correction e.d w a x
    rw [e.real _ hx,← hp.1] at hu
    rw [scalarWord,dite_eq_left h,map_mul,e.scalar _ _ hx,← hp.2.1]
    change read x (correction e.d w a) * t.actual η p.x (tiny w a) = _
    rw [he,Grade.Raw.L,Grade.Raw.law_entry p.exchangeable,Grade.Raw.law_entry p.exchangeable,
      ite_eq_left h,ite_eq_left hh,← mul_assoc,hu]
    rfl
  rw [scalarWord,dite_eq_right h,map_zero,Grade.Raw.L,Grade.law_moment,ite_eq_right h]

open Scaling.Selection.Letter.Period.Magnetic.Short.Free (pins)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional_single product)

theorem raw_aligned (hf : Fit F) (p : S) (hp : Fits Y D δ x p) (hx : |x| < r) :
    Aligned (read x).toRingHom e.L p.L := by
  refine ⟨fun _ => rfl,fun w => ?_⟩
  have he : word (Curve r) w = AddMonoidAlgebra.single (pins w) 1 :=
    product (Curve r) (fun i => (w.2 i).pin) Finset.univ.val
  change read x (e.L (word (Curve r) w)) = p.L (word ℝ w)
  rw [he,L,functional_single,one_mul,e.raw_scalar hf p hp hx,
    moment,Mark.Source.list_word,product,Multiset.map_id,Grade.word_pins]

theorem raw_change (p : S) (hp : Fits Y D δ x p) (hx : |x| < r) :
    change (read x).toRingHom e.V = p.D := (e.dual _ hx).trans hp.2.2.symm

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
