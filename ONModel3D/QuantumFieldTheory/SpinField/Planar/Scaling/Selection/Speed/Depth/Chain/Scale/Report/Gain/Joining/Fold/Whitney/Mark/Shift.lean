module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Trial
import Mathlib.Tactic.Positivity

/-! Test one thin arm, then the arm with its raw mark. The same scalar comparison applies to both and to the depth-zero reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index axis Sensed)
open Expense (pointKernel)
open Layout (budget)
open scoped Classical Topology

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
variable {δ : ℝ}
    (z : Trial K g j mark w p H L c hb x) (z' : Trial K g j mark w p H L c hb' x')

def Shift (K : Channel (width m) A) (j : ℕ) {W : Finset Site}
    (q q' : Model (↥W → A)) (p : Read.Budget k) (δ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {V : Kernel (↥W → A) I} {l : ℕ},
    l ≤ j → Sensed K (j^B) l V.prob → Read.Similar q q' V k p.t δ

variable (hs : Shift K j (table hb (Survey.sites K (Entry.thin m g j) w) x)
    (table hb' (Survey.sites K (Entry.thin m g j) w) x') p δ) (hd : p.Z^2*δ ≤ p.η)
include hs hd

set_option maxHeartbeats 1200000

omit [Nonempty A] in
theorem shift {I : Type} [Fintype I] {V : Kernel (↥S → A) I}
    (hv : Sensed K (j^B) j V.prob) : Read.Similar (Q) (Q') V k p.t p.η := by
  intro f hf
  have he := hs (V := V) le_rfl hv f hf
  exact he.trans ((le_mul_of_one_le_left ((abs_nonneg _).trans he) (one_le_pow₀ p.mark)).trans hd)

omit [Nonempty A] in
include h z z' in
theorem inverse :
    |Read.value k p.t (u (w.get i)) - Read.value k p.t (v (w.get i))| ≤ p.E/p.M := by
  have h₁ : (Q).Faithful R k p.radius (1/2) p.η := z.stable (Nat.zero_le _) (pair h i)
  have h₂ : (Q').Faithful R k p.radius (1/2) p.η := z'.stable (Nat.zero_le _) (pair h i)
  have h₃ : Read.Similar (Q) (Q') R k p.t δ := hs (Nat.zero_le j) (pair h i)
  refine Read.root_cost p
    (Leaf.normalizer_square K Y mark U s (-(j:ℤ)) x (w.get i) (z.pair i))
    (Leaf.normalizer_square K Y mark U s' (-(j:ℤ)) x' (w.get i) (z'.pair i))
    (z.size i) (z'.size i) (z.upper i) (z'.upper i)
    (cost i hb z.consistent z.marker h₁)
    (cost i hb' z'.consistent z'.marker h₂) ?_
  rw [← raw i hb z.consistent,← raw i hb' z'.consistent]
  exact (h₃.scale (pow_pos p.lower _) (bounded z.marker)).trans hd

include h z z' in
theorem mass :
    Read.mass (Q) (ring h i) (Read.readout p (F i)-Read.readout p (G i)) ≤ 22*p.E :=
  Read.single (z.signed h i) (z'.signed h i)
    (shift hs hd (one h i)) (shift hs hd (together h i)) (inverse h i z z' hs hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
