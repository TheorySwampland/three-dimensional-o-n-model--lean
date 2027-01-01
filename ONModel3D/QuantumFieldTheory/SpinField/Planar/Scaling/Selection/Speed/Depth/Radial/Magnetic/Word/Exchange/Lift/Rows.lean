module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Product
import Mathlib.Tactic.Ring

/-! Passing a finite private report through one complete block adds one to its original depth. The equality holds pointwise on arbitrary full configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s k j m b N : ℕ} {n : ℤ} {x : X}
    {S T : Finset Site} {K : Channel b A} {r η M : ℝ}

open UniqueCFT.Report (Law)
open Survey.History (embed support_mono)
open Meet.Erase (inputs rows)
open Entry (Ring support sample Output)
open Letter.Packet.Field.Overlap (marginal)

variable [Nonempty A] {K₀ : Channel (width m) A}
    {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

def deeper (r : Entry.Ring) : Entry.Ring := (r.1+1,r.2)

omit [Nonempty A] in
theorem average (K₀ : Channel (width m) A) (P : Kernel (↥S → A) I)
    (f : I → Direction) (y : ↥(K₀.support S) → A) :
    report (block K₀ S) (report P f) y =
      ∑ i, C ((K₀.block S y).mean fun z => P.prob z i)*f i := by
  simp only [report,block,Law.mean,map_sum,mul_sum,sum_mul,map_mul,mul_assoc]
  exact sum_comm

theorem row (K₀ : Channel (width m) A) (R : Entry.Ring)
    (h : support K₀ R ⊆ S) (e : support K₀ (deeper R) ⊆ T)
    (w : Site → A) (i : Output A R) :
    (K₀.block S (view (K₀.support S) w)).mean (fun z => (sample K₀ R h).prob z i) =
      (sample K₀ (deeper R) e).prob (view T w) i := by
  let q := fun i : ↥S => K₀.rule ((view (K₀.support S) w) ∘ K₀.address i)
  let g := fun z : ↥(support K₀ R) → A => (rows K₀ R.2 R.1 z).mass i
  refine (marginal q (embed h) g).trans ?_
  change _ = ((K₀.block (support K₀ R) (view (K₀.support (support K₀ R)) w)).bind
      (rows K₀ R.2 R.1)).mass i
  rfl

theorem report_row (K₀ : Channel (width m) A) (R : Entry.Ring)
    (h : support K₀ R ⊆ S) (e : support K₀ (deeper R) ⊆ T)
    (w : Site → A) (f : Output A R → Direction) :
    report (block K₀ S) (report (sample K₀ R h) f) (view (K₀.support S) w) =
      report (sample K₀ (deeper R) e) f (view T w) := by
  rw [average]
  refine sum_congr rfl fun i _ => ?_
  rw [row K₀ R h e w i]

omit [Nonempty A] in
theorem split (K₀ : Channel (width m) A) {P : Kernel (↥S → A) I}
    {V : Kernel (↥S → A) J} {D E : Set Site} (hp : P.Uses D) (hv : V.Uses E)
    (h : Disjoint D E) (x : ↥(K₀.support S) → A) (f : I → Direction) (g : J → Direction) :
    report (block K₀ S) (report P f * report V g) x =
      report (block K₀ S) (report P f) x * report (block K₀ S) (report V g) x := by
  rw [report_mul,average,average,average,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (K₀.block S x).mean (fun z => (P.join V).prob z (i,j)) =
      (K₀.block S x).mean (fun z => P.prob z i) * (K₀.block S x).mean (fun z => V.prob z j) :=
    Law.array_disjoint (hp.reads i) (hv.reads j) (Kernel.cells_disjoint h)
      (fun t : ↥S => K₀.rule (x ∘ K₀.address t))
  rw [he,map_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift
end
