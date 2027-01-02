module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Marginal

/-! Use the true background law only to normalize densities and bound the negative part of the signed fresh marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
variable [MeasurableSpace A] {q q' : Letters A}
    {Y : Type} [Fintype Y] {D : Kernel (↥S → A) Y}
    {L : Kernel ((↥S → A) × Y) I} {R : Kernel ((↥S → A) × Y) J}

local notation "Q" => triple D L R
local notation "E" => add D L
local notation "P" => add D R

set_option maxHeartbeats 3000000 in
theorem append [MeasurableSingletonClass A] (hu : Reads (entries q S) U s i) (hq : ∀ y, 0 < entries q S y)
    (hu' : Reads (entries q' S) U s' i) (hq' : ∀ y, 0 < entries q' S y)
    (hp : ∀ y, 0 < outcome q D y) (hp' : ∀ y, 0 < outcome q' D y)
    (hd : 1 ≤ d) (hδ : 0 < δ) (hb : Budget α M δ H ε η k d)
    (hm : Shield.mix univ (outcome q Q) Prod.fst Ring.swap δ)
    (hm' : Shield.mix univ (outcome q' Q) Prod.fst Ring.swap δ)
    (h : Switch.Bound (record L R hp) (scalar Q U s i (α • x) k)
      (scalar D U s i (α • x) k) (scalar E U s i (α • x) k)
      (scalar P U s i (α • x) k) d M δ)
    (h' : Switch.Bound (record L R hp') (scalar Q U s' i (α • x') k)
      (scalar D U s' i (α • x') k) (scalar E U s' i (α • x') k)
      (scalar P U s' i (α • x') k) d M δ)
    (hcost : Charge E U s i x k d M)
    (hf : distance U s s' i (α • x) (α • x') k E ≤ δ) :
    distance U s s' i (α • x) (α • x') k Q ≤
      distance U s s' i (α • x) (α • x') k P + 6*ε := by
  have ht := (as_mass hu hq hu' hq' E (α • x) (α • x') k).symm.trans_le hf
  have hr := Observation.rare (F := E) (x := x) (k := k) (d := d)
    hu hb.pos hb.small hcost.2.2
  have he := exchange (q := record L R hp) (q' := record L R hp') hd hb.price hb.mass hδ
    hm hm' h h' (Toll.total q E) (hr.trans hb.rare)
    (marginal hu hq D L (α • x) k) (marginal hu' hq' D L (α • x') k) ht
  refine (as_mass hu hq hu' hq' Q _ _ _).trans_le (he.trans ?_)
  exact add_le_add (as_mass hu hq hu' hq' P _ _ _).symm.le
    (mul_le_mul_of_nonneg_left hb.cost (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
