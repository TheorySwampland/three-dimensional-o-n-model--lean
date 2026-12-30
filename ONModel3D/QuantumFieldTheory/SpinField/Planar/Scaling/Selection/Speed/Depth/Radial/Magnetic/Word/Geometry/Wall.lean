module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Guard
import Mathlib.Tactic.NormNum

/-! The open word remains inside the current mark. The removed part
is paired with an exterior row, so the word recorded by the cut is
separated. This also gives the separation needed in the Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical
open Filter
open Stress.Insertion.Radial (Word)
open scoped Topology

variable {s : Shape} {A B ε : ℝ} {x : Data s}
    {u v : Atom s} {w z : Multiset (Atom s)} {t : Point 2} {r : ℝ}
    {κ : Type} [Fintype κ] {a b : ℝ}
    {c : κ → Eliminate.Label a b →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    (h : Margin ε c d) (Δ : ℝ) {P : Program (Atom s) (Key s κ)}

namespace Margin

include h

omit [Fintype κ] in
theorem inside (hB : 0 < B) (hb : b ≤ 1/4) (x : Data s)
    (i : Chain s) (j : ℕ) (hj : j < s.2.2 i + 1) (k : κ) :
    Guard B ε x (((scheme Δ c d s).wall i j).inside k)
      (Inside B ε x (x.2 i).1 (scale B x i j / 2)) := by
  dsimp only [scheme]
  refine Guard.combine (κ := κ) (fun w : (c k).support => c k w.val) fun w =>
    Guard.word (B := B) (ε := ε) (x := x) ?_ (fun _ hu => left hB h.small hb x i j w.val hu)
  exact safe_points hB h.positive.le x i j hj _ _ (h.inner k w)
    fun l => (w.val.property l).2.le.trans (hb.trans (by norm_num))

omit [Fintype κ] in
theorem outside (hB : 0 < B) (x : Data s)
    (i : Chain s) (j : ℕ) (hj : j < s.2.2 i + 1) (k : κ) :
    Guard B ε x (((scheme Δ c d s).wall i j).outside k)
      (Outside B ε x (x.2 i).1 (scale B x i j / 2)) := by
  dsimp only [scheme]
  refine Guard.combine (κ := κ) (fun w : (d k).support => d k w.val * (w.val.val.scale Δ)⁻¹) fun w =>
    Guard.word (B := B) (ε := ε) (x := x) ?_ (fun _ hu => right hB h.small x i j w.val hu)
  exact safe_points hB h.positive.le x i j hj _ _ (h.outer k w)
    fun l => (Flow.Pattern.inverted_high w.val l).2.le

omit [Fintype κ] in
theorem pair (hB : 0 < B) (i : Chain s) (j : ℕ) (hj : j < s.2.2 i + 1) (k : κ)
    (hp : Guard B ε x P (Inside B ε x (x.2 i).1 (scale B x i j / 2))) :
    Guard B ε x ((((scheme Δ c d s).wall i j).outside k).mul P) (fun _ => True) :=
  (h.outside Δ hB x i j hj k).mul hp hB h.positive.le (fun _ _ ho hi => ho.apart hi)
    (fun _ _ => trivial) (fun _ _ => trivial)

omit [Fintype κ] in
theorem gram (hB : 0 < B) (hb : b ≤ 1/4) (x : Data s)
    (i : Chain s) (j : ℕ) (hj : j < s.2.2 i + 1) (k l : κ) :
    let W := (scheme Δ c d s).wall i j
    ∀ z, Safe B ε x (((W.outside k).mul (W.inside l)).free z) :=
  (h.pair Δ hB i j hj k (h.inside Δ hB hb x i j hj l)).free

theorem erase (hB : 0 < B) (hb : b ≤ 1/4) (i : Chain s) (j : ℕ)
    (hj : j < s.2.2 i + 1)
    (hp : Guard B ε x P (Inside B ε x (x.2 i).1 (scale B x i j / 2))) :
    Guard B ε x (((scheme Δ c d s).wall i j).erase P)
      (Inside B ε x (x.2 i).1 (scale B x i j / 2)) := by
  rw [Cut.Wall.erase]
  refine hp.sub (Guard.combine _ fun kl => ?_)
  exact (h.inside Δ hB hb x i j hj kl.1).mul_empty
    ((Guard.gate i j hj kl.1 kl.2).mul_empty (h.pair Δ hB i j hj kl.2 hp).close
      hB h.positive.le) hB h.positive.le

theorem packet (hB : 1 ≤ B) (hb : b ≤ 1/4) (i : Chain s) (n : ℕ) (hn : n ≤ s.2.2 i)
    (hp : Guard B ε x P (Inside B ε x (x.2 i).1 (scale B x i 0 / 2))) :
    Guard B ε x (Cut.Wall.packet ((scheme Δ c d s).wall i) P (n+1))
      (Inside B ε x (x.2 i).1 (scale B x i n / 2)) := by
  have hb' := zero_lt_one.trans_le hB
  induction n with
  | zero =>
    rw [Cut.Wall.packet,Cut.Wall.packet]
    exact h.erase Δ hb' hb i 0 (Nat.lt_succ_of_le hn) hp
  | succ n ih =>
    rw [Cut.Wall.packet]
    refine h.erase Δ hb' hb i (n+1) (Nat.lt_succ_of_le hn) ?_
    have hm : scale B x i n ≤ scale B x i (n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ _)) (x.2 i).2.property.le
    exact (ih (Nat.le_of_succ_le hn)).mono fun _ hu =>
      hu.mono (div_le_div_of_nonneg_right hm two_pos.le)

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
