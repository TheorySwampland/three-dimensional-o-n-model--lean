module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Disclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Output

/-! Carry the terminal observation out to a chosen reporting
radius. Keep only the inner and outer initial histories, omitting
the hidden leaves in the intervening gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word pair root word_measurable)
open Meet.Separation (origin history remote measurable_history measurable_remote)
open MeasureTheory ProbabilityTheory
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} (K : Site → Word H r → Law A) (q : Measure (Site → H))

open Magnetic.Word.Ring (Panel distribution panel_sum split_transition)
open Meet.Separation (Outside)
variable {L : ℕ}

abbrev Full (A H : Type) (r L N : ℕ) := Word A L × Word (Word H r) N

abbrev Reduced (A H : Type) (r p n L N : ℕ) :=
  Panel A H r (combine p r) n N × Outside A n L

def actual (hL : L ≤ N) (w : Full A H r L N) :=
  origin q w.2 * (transition K (extract hL w.2)).mass w.1

def later (_hn : n ≤ L) (hL : L ≤ N) (_ : Word A n)
    (z : Word A n × Outside (Word H r) n N) :=
  Ring.outside K (n := n) (N := L) (fun i => z.2 ⟨i.val,mem_sdiff.mpr
    ⟨Cut.box_subset hL (mem_sdiff.mp i.property).1,(mem_sdiff.mp i.property).2⟩⟩)

def reduced (p : ℕ) (hn : n ≤ L) (hL : L ≤ N) :=
  extend (later K hn hL) (distribution K q (combine p r) n N)

def trim (hp : p ≤ n) (hn : n ≤ L) (hL : L ≤ N) (x : Full A H r L N) : Reduced A H r p n L N :=
  ((extract hn x.1,root le_rfl (extract (hp.trans (hn.trans hL)) x.2),
    extract hn x.1,extra n x.2),extra n x.1)

variable [IsProbabilityMeasure q]

theorem panel_push (hp : p ≤ n) (hn : n ≤ L) (hL : L ≤ N) :
    Push (actual K q hL) (reduced K q p hn hL) (trim hp hn hL) := by
  intro F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  let G := fun t : Panel A H r (combine p r) n N =>
    ∑ x, (later K hn hL t.1 t.2.2).mass x * F (t,x)
  have he : ∑ t, ∑ x, reduced K q p hn hL (t,x) * F (t,x) =
      ∑ t, distribution K q (combine p r) n N t * G t := by
    simp only [reduced,extend,G,mul_assoc,← mul_sum]
  rw [he,panel_sum K q hp (hn.trans hL) le_rfl]
  refine sum_congr rfl fun w _ => ?_
  simp only [actual,mul_assoc,← mul_sum]
  rw [split_transition K hn (extract hL w) (fun y => F (trim hp hn hL (y,w)))]
  simp only [trim,extract_glue,extra_glue,G,later]
  rfl

omit [Fintype A] [Fintype H] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H] in
theorem trim_label (hp : p ≤ n) (hn : n ≤ L) (hL : L ≤ N) (x : Full A H r L N) :
    label (trim hp hn hL x) = Ring.divide A hn x.1 := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
