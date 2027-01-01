module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Rescale

/-! Recover all ordinary moments in the same coefficient algebra. At collisions the physical law is exactly zero, and no local units are chosen there. -/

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

open Scaling.Selection.Letter.Period.Magnetic.Short.Free (pins)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (product)

namespace Input

variable (e : Input t η Y D δ Δ r)

def scalarWord (w : Flow.Family) : Curve r :=
  if h : Function.Injective (locations w) then
    correction e.d w (F.finer (sizeIndex F h)) * e.U (tiny w (F.finer (sizeIndex F h)))
  else 0

theorem scalarWord_read (hf : Fit F) (p : S) (hd : p.δ = δ x) (hy : p.x = Y x)
    (hx : |x| < r) (w : Flow.Family) :
    read x (e.scalarWord w) = moment p.L w := by
  by_cases h : Function.Injective (locations w)
  · rw [scalarWord,dite_eq_left h,map_mul,e.scalar _ _ hx,← hy,plain_read hf p h]
    exact rescale p e.d ((e.real _ hx).trans hd.symm) h _
  rw [scalarWord,dite_eq_right h,map_zero,Grade.Sample.L,Grade.law_moment,ite_eq_right h]

def L : Mark.Space (Curve r) →ₗ[Curve r] Curve r :=
  functional fun m : Multiset Leg => e.scalarWord (Mark.Source.list id m)

theorem aligned (hf : Fit F) (p : S) (hd : p.δ = δ x) (hy : p.x = Y x) (hx : |x| < r) :
    Aligned (read x).toRingHom e.L p.L := by
  refine ⟨fun _ => rfl,fun w => ?_⟩
  have he : word (Curve r) w = AddMonoidAlgebra.single (pins w) 1 :=
    product (Curve r) (fun i => (w.2 i).pin) Finset.univ.val
  change read x (e.L (word (Curve r) w)) = p.L (word ℝ w)
  rw [he,L,functional_single,one_mul,e.scalarWord_read hf p hd hy hx,
    moment,Mark.Source.list_word,product,Multiset.map_id,Grade.word_pins]

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
