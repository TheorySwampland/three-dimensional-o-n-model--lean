module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Change
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare the two independent products at the common physical depth. Each clipping error is charged once per word, with a degree-independent base. -/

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
variable (hs : Shift K j (table hb (Survey.sites K (Entry.thin m g j) w) x)
    (table hb' (Survey.sites K (Entry.thin m g j) w) x') p δ) (hd : p.Z^2*δ ≤ p.η)

local notation "V" => fun i : Index w => ring h i
local notation "U₀" => Kernel.independent (I := fun i : Index w => Entry.Output A (Y (w.get i))) V

set_option maxHeartbeats 1200000 in
include h z z' hs hd in
theorem joint :
    |Read.value k p.t (Leaf.reduced T D x k p.radius H (1/2)) -
      Read.value k p.t (Leaf.reduced T D' x' k p.radius H (1/2))| ≤
      p.E*(48*(1+2*p.H))^(w.length+1) := by
  have h₁ : (Q).Faithful U₀ k p.radius (1/2) p.η := z.stable (depth_le m j) (rings h)
  have h₂ : (Q').Faithful U₀ k p.radius (1/2) p.η := z'.stable (depth_le m j) (rings h)
  have hr : Read.Similar (Q) (Q') U₀ k p.t p.η := shift hs hd (rings h)
  have hf := Read.joint (p := p) («P» := V) (f := F) (g := G) h₁ h₂ hr z.bound z'.bound
    (fun i => mass h i z z' hs hd)
  rw [← Leaf.law_forecast K Y mark x w z.consistent hb (fun i => (h.single i).within),
    ← Leaf.law_forecast K Y mark x' w z'.consistent hb' (fun i => (h.single i).within)]
  rw [show Fintype.card (Index w) = w.length by simp [Index]] at hf
  exact hf

def costBase (H L : ℝ) := 3*max (2*L) (48*(1+2*H))

omit [Nonempty A] [Fintype A] in
theorem costBase_one (hH : 1 ≤ H) (L : ℝ) : 1 ≤ costBase H L := by
  unfold costBase
  linarith only [hH,le_max_right (2*L) (48*(1+2*H))]

omit [Nonempty A] [Fintype A] in
theorem total {n : ℕ} (hL : 0 ≤ L) :
    p.E*(2*L)^(n+1) + p.E*(48*(1+2*p.H))^(n+1) + p.E*(2*L)^(n+1) ≤
      p.E*costBase p.H L^(n+1) := by
  let d := max (2*L) (48*(1+2*p.H))
  have h₀ := p.sup
  have he := p.nonneg
  have hp : 0 ≤ d := le_trans (by positivity) (le_max_left _ _)
  have hf : p.E*(2*L)^(n+1) ≤ p.E*d^(n+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _) he
  have hg : p.E*(48*(1+2*p.H))^(n+1) ≤ p.E*d^(n+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) he
  change _ ≤ p.E*(3*d)^(n+1)
  rw [mul_pow (3:ℝ) d]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.succ_ne_zero n)) (by positivity)) he)
  linarith only [hf,hg]

include h z z' hs hd in
theorem words (hL : 0 ≤ L) :
    |Read.value k p.t ((T).series D x) - Read.value k p.t ((T).series D' x')| ≤
      p.E*costBase p.H L^(w.length+1) := by
  have h₁ := (Read.bound p.wide k p.t _).trans z.cut
  have h₂ := (Read.bound p.wide k p.t _).trans z'.cut
  rw [Read.sub,abs_sub_comm] at h₁
  rw [Read.sub] at h₂
  have ht := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ (joint h z z' hs hd))) h₂)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at ht
  exact ht.trans (total hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Mark
end
