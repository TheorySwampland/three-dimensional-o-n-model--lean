module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Evaluate

/-! Matching scalar parts at each mark gives the observed scalar menu
at every cut, including the outer measurement at the final cut. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Finset PowerSeries WordJet TreeJet Critical Reference Network
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A κ : Type} {m N j B n i : ℕ} {R ρ τ r : Spacing} {p : Site}
    {f : Readout A Direction m N j ρ} {g : Readout A ℝ m N j ρ}

def Fixed (p : Site) (τ r : Spacing)
    (f : Readout A Direction m N j ρ) (g : Readout A ℝ m N j ρ) : Prop :=
  ∀ x, QFTInfra.Foundation.radius x ≤ 4 → ∀ c o,
    coeff 0 (f (mark p τ r x c) o) = g (mark p τ r x c) o

theorem Fixed.product (h : Fixed p τ r f g) (w : Word) (x : Fin w.length → Point 2)
    (hx : ∀ l, QFTInfra.Foundation.radius (x l) ≤ 4)
    (o : ∀ l, Entry.Output A (array m N j p ρ τ r w x l)) :
    coeff 0 (batch p τ r f w x o) = batch p τ r g w x o := by
  rw [batch,batch,coeff_zero_eq_constantCoeff_apply,map_prod]
  exact prod_congr rfl fun l _ => (coeff_zero_eq_constantCoeff_apply _).symm.trans
    (h _ (hx l) _ _)

theorem value_zero {V : Finset Site} (L : Menu (↥V → A))
    (he : ∀ i o, coeff 0 (L.f i o) = L.g i o) (x : ↥V → A) :
    coeff 0 (L.value x) = L.observed x := by
  have hx (i) (o) : constantCoeff (L.f i o) = L.g i o :=
    (coeff_zero_eq_constantCoeff_apply _).symm.trans (he i o)
  simp only [Menu.value,Menu.observed,report,discrete,Finset.sum_apply,Pi.mul_apply,
    coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,constantCoeff_C,hx]

namespace Context

variable [Fintype A] [Fintype κ] [DecidableEq κ] {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}
    (h : Context K N j B n p R ρ F b ε r) (Q : Model (↥(domain m j) → A))
    (u : ℕ → Readout A Direction m N j ρ) (v : ℕ → Readout A ℝ m N j ρ)

theorem zero_inside (hi : i < n) (he : Fixed p b.unit (level F.ratio r i) (u i) (v i))
    (z : κ) (x : ↥(domain m j) → A) :
    coeff 0 ((h.system Q u v).inside i z x) = (h.inside hi.le (u i) (v i) z).observed x := by
  rw [h.system_inside Q u v hi]
  refine value_zero _ ?_ x
  intro w o
  exact he.product w.val.val w.val.val.point
    (fun l => (w.val.property l).2.le.trans (b.small.trans (by norm_num))) o

theorem zero_outside (hi : i ≤ n) (he : Fixed p b.unit (level F.ratio r i) (u i) (v i))
    (z : κ) (x : ↥(domain m j) → A) :
    coeff 0 ((h.system Q u v).outside i z x) = (h.outside hi (u i) (v i) z).observed x := by
  rw [h.system_terminal Q u v hi]
  refine value_zero _ ?_ x
  intro w o
  exact he.product w.val.val w.val.val.outer
    (fun l => (Flow.Pattern.inverted_high w.val l).2.le) o

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
