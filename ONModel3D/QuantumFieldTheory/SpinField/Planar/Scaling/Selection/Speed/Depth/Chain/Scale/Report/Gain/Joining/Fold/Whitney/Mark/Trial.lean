module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
import Mathlib.Tactic.Positivity

/-! One physical visit at a fixed degree. Each inverse square root is estimated separately, independently of the length of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index axis Sensed)
open Expense (pointKernel)
open Layout (budget)
open scoped Classical Topology

theorem late_rect {l : Filter ℕ} {N : ℕ → ℕ} {f : ℕ × ℕ → Prop}
    (h : ∀ᶠ z in late l N, f z) :
    ∃ D, ∀ᶠ s in l, ∀ j ∈ Icc D (N s), f (s,j) :=
  (later_iff (l := l) (T := N) (f := fun s j => f (s,j))).mp h

variable {A : Type} [Fintype A] {m g j k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
    {mark : Fin 2 → A → ℝ}
    (h : Expense.Record K g j w) (i : Index w)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {s s' : ℕ} {x x' : X} {n : ℤ}
    {p : Read.Budget k}
local notation "Y" => Entry.thin m g j
local notation "S" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "a" => w.get i

local notation "T" => Survey.panel K Y mark w
variable [Nonempty A] {hb : Baseline U s (-(j:ℤ))} {hb' : Baseline U s' (-(j:ℤ))}
    {H L c : ℝ}

local notation "Q" => table hb S x
local notation "Q'" => table hb' S x'
local notation "u" => Leaf.normalizer K Y mark U s (-(j:ℤ)) x
local notation "v" => Leaf.normalizer K Y mark U s' (-(j:ℤ)) x'
local notation "R" => reference K g j w i
local notation "P" => point K g j w i
local notation "F" => fun t : Index w => Leaf.forecast K Y mark U s (-(j:ℤ)) x (w.get t) k p.radius H (1/2)
local notation "G" => fun t : Index w => Leaf.forecast K Y mark U s' (-(j:ℤ)) x' (w.get t) k p.radius H (1/2)
local notation "D" => Profile.test U s (-(j:ℤ))
local notation "D'" => Profile.test U s' (-(j:ℤ))

set_option maxHeartbeats 1200000

structure Trial (K : Channel (width m) A) (g j : ℕ) (mark : Fin 2 → A → ℝ)
    (w : List Signal.Mark) (p : Read.Budget k) (H L c : ℝ)
    (hb : Baseline U s (-(j:ℤ))) (x : X) : Prop where
  consistent : Consistent U s (-(j:ℤ))
  stable : StableLaw K B j k p.radius (1/2) p.η ((table hb (Survey.sites K (Entry.thin m g j) w) x))
  marker : ∀ b y, |mark b y| ≤ p.Z
  clip : 1 ≤ H
  large : 2*H ≤ p.H
  loss : exp (-c*j)*Leaf.defect k L ≤ p.E
  directional : Leaf.Directional (Survey.panel K (Entry.thin m g j) mark w) (Profile.test U s (-(j:ℤ))) x k p.radius H (1/2) c L j
  pair : ∀ i : Index w, 0 < Profile.base ((Profile.test U s (-(j:ℤ))) (Leaf.pair K (Entry.thin m g j) mark (w.get i)))
  size : ∀ i : Index w, testNorm k p.radius ((Leaf.normalizer K (Entry.thin m g j) mark U s (-(j:ℤ)) x) (w.get i)) ≤ 2*coeff 0 ((Leaf.normalizer K (Entry.thin m g j) mark U s (-(j:ℤ)) x) (w.get i))
  upper : ∀ i : Index w, testNorm k p.radius ((Leaf.normalizer K (Entry.thin m g j) mark U s (-(j:ℤ)) x) (w.get i)) ≤ p.M
  cut : testNorm k p.radius (Leaf.reduced (Survey.panel K (Entry.thin m g j) mark w) (Profile.test U s (-(j:ℤ))) x k p.radius H (1/2) - ((Survey.panel K (Entry.thin m g j) mark w)).series (Profile.test U s (-(j:ℤ))) x) ≤
    p.E*(2*L)^(w.length+1)

variable (z : Trial K g j mark w p H L c hb x)
include z

omit [Nonempty A] in
theorem Trial.bound (o : Entry.Output A (Y (w.get i))) : testNorm k p.radius (F i o) ≤ p.H :=
  (Exchange.Lift.clipped z.clip (by norm_num) le_rfl
    (mul_nonneg p.positive.le (zero_le_one.trans p.wide)) le_rfl _).trans z.large

omit z [Nonempty A] [Fintype A] in
theorem depth_le (m j : ℕ) : j ≤ budget m 1*j :=
  Nat.le_mul_of_pos_left _ (by unfold budget; omega)

theorem Trial.signed :
    Read.Signed p (Q) P (ring h i) (mark (w.get i).2.2) (u (w.get i)) (F i) := by
  refine ⟨z.marker _,z.upper i,z.bound i,z.stable (depth_le m j) (one h i),
    z.stable (depth_le m j) (together h i),?_⟩
  intro f hf
  exact (Exchange.Lift.read_self hb z.consistent z.directional
    (fun t => (h.single t).within) i (center K g j w i).property f hf).trans z.loss

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
