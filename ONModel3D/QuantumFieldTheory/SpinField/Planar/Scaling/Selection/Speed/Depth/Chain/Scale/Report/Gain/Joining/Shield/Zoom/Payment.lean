module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Charge a graph-dependent terminal radius to one fixed overhead,
half the reserved exponential per attachment, and a geometric
premium on the occupied levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Shield.Lattice (Space)
open Frontier.Letter (Forest Length)

variable {M : Type} {F : Forest M} {a : ℕ → ℕ} {L n j J : ℕ}
    {r b C : ℝ} {x : Space} {e : M}

open Shield.Lattice (size size_pos size_later)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Frontier.Letter.Physical.Ancestor (names)
open Frontier.Letter.Initial (cap)
open Real (exp)

variable {m ℓ N l : ℕ} {P : Experiment.Layout m} {S : Finset P.Index} {B ρ η₀ : ℝ}

theorem raise (hm : 0 < m) (a : ℕ) : (1:ℝ)+a ≤ (width m:ℝ)^a := by
  have hw : 2 ≤ width m := by unfold width; omega
  have hu : a+1 ≤ width m ^ a := (Nat.lt_two_pow_self (n := a)).trans_le (Nat.pow_le_pow_left hw a)
  rw [add_comm]
  exact_mod_cast hu

def overhead (L : ℕ) (C : ℝ) := ⌈2*C+(L:ℝ)^2⌉₊


theorem raise_real (hm : 0 < m) (x : ℝ) : x ≤ (width m:ℝ)^⌈x⌉₊ :=
  (Nat.le_ceil x).trans ((le_add_of_nonneg_left zero_le_one).trans (raise hm _))

theorem expanded (hm : 0 < m) (hr : 0 < r) (hb : 1 ≤ b) (A J : ℕ) :
    extent L C r b A J ≤ r * (width m:ℝ)^(overhead L C + (A + ⌈b⌉₊ * J)) := by
  rw [extent,pow_add,pow_add,pow_mul]
  have : 0 < (width m:ℝ) := Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  have h₀ : 2*C + (L:ℝ)^2 ≤ (width m:ℝ)^overhead L C := raise_real hm _
  have h₁ := raise hm A
  have h₂ := pow_le_pow_left₀ (zero_le_one.trans hb) (raise_real hm b) J
  refine (mul_le_mul (mul_le_mul h₀ h₁ (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left h₂ hr.le) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem terminal (hm : 0 < m) (hh : Cluster P ℓ N S l)
    (h : Length F a L) (hb : 1 ≤ b) (hc : 0 ≤ C)
    (hu : ∀ j < n, h.scale j ≤ size m ℓ N l*b^j)
    (hx : ∀ e, F.birth e < n → e ∉ F.event → dist (F.pos e) x ≤ C*size m ℓ N l)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (ha : ρ * packingFee 1 ≤ 1/2)
    (hd : ρ * (⌈b⌉₊ * packingFee 1 : ℕ) ≤ η₀) :
    ∃ l' ≥ l, (∀ y, footprint h n x C (size m ℓ N l) y → dist y x ≤ size m ℓ N l') ∧
      cap B ρ (names P ℓ l' S).card ≤
        cap B ρ ((names P ℓ l S).card + overhead L C * packingFee 1) *
        exp (((∑ j ∈ range n, a j : ℕ):ℝ)/2 + η₀*active a n) := by
  let A := ∑ j ∈ range n, a j
  let q := overhead L C + (A + ⌈b⌉₊ * active a n)
  refine ⟨l+q,Nat.le_add_right _ _,?_,?_⟩
  · intro y hy
    rw [size_later]
    exact (extent_bound h (size_pos ..) hb hc hu
      (fun _ hj ha => (Nat.le_succ _).trans (active_bound hj ha)) hx hy).trans
        (expanded hm (size_pos ..) hb A (active a n))
  refine pay (u := packingFee 1) (v := ⌈b⌉₊ * packingFee 1) hB hρ ha hd ((hh.extra hm q).trans_eq ?_)
  unfold q A
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
