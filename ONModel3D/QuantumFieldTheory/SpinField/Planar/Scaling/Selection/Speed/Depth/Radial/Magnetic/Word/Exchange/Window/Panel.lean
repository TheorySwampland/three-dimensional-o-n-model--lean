module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Detect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The ready word is tested once as a whole and once at each arm. Its original reference amplitude remains available at the larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox Index)
open Meet.Mixing (mean)
open Wedge (tolerance)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {m g k s j : ℕ} {n : ℤ} {l : Filter ℕ} {N : ℕ → ℕ} {x : X}
    {K : Channel (width m) A} {v : Letters A}
    {t : Cost.Rate k} {mark : Fin 2 → A → ℝ} {w : List Signal.Mark}
    {c B H : ℝ}
local notation "Y" => Entry.thin m g j
local notation "S" => Survey.sites K Y w

structure Panel (K : Channel (width m) A) (g j : ℕ) (mark : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (U : ℤ → Expansion ℕ A X) (s : ℕ) (n : ℤ) (x : X) (v : Letters A)
    (t : Cost.Rate k) (H c B : ℝ) : Prop where
  record : Expense.Record K g j w
  consistent : Consistent U s n
  exact : Profile.base ∘ Profile.test U s n («S» := Survey.sites K (Entry.thin m g j) w) =
    mean v (Survey.sites K (Entry.thin m g j) w)
  joint : Leaf.Close (Survey.panel K (Entry.thin m g j) mark w) (Profile.test U s n) x
    (mean v (Survey.sites K (Entry.thin m g j) w)) k (t.s j) H (tolerance k) c B j
  isolated : Leaf.Directional (Survey.panel K (Entry.thin m g j) mark w) (Profile.test U s n) x
    k (t.s j) H (tolerance k) c B j
  norm : ∀ i : Index w, testNorm k (t.r j) (Leaf.normalizer K (Entry.thin m g j) mark U s n x (w.get i)) ≤
    2*(√(Profile.base (Profile.test U s n (Leaf.pair K (Entry.thin m g j) mark (w.get i)))))⁻¹

variable (h : Panel K g j mark w U s n x v t H c B)
include h

theorem Panel.observe (hb : Baseline U s n) {T : Finset Site}
    (hi : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ T) :
    Leaf.Observed K Y mark x w hb hi k (t.s j) H (tolerance k) c B j :=
  Leaf.observe K Y mark x w hb hi h.consistent h.exact h.joint

theorem Panel.sites : S ⊆ box (Probe.size (Layout.budget m 1) (j+1)) :=
  h.record.sites.trans (Critical.Cut.box_subset (Nat.ceil_mono (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)))))

theorem Panel.inside (i : Index w) : Entry.support K (Y (w.get i)) ⊆ box (extentBox m j) :=
  (h.record.single i).within.trans h.record.parcel.inside

theorem Panel.separate : Pairwise fun i u : Index w =>
    Disjoint (Entry.support K (Y (w.get i))) (Entry.support K (Y (w.get u))) :=
  fun i u he => h.record.parcel.remote h.record.interior h.record.base h.record.positive i u he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window
end
