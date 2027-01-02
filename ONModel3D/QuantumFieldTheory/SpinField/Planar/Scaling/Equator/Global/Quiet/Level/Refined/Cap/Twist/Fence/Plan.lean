module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All terminal prefixes use the very same small-chart cost and
the same local reserve. The area bound depends only on the nine
original supports and a fixed number of circular grid cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence

open Set Metric Real
open Exact (multiplier piece)
open Dome (origin radius)
open Twist.Fan (point angle width)
open Cell (envelope chartRadius)
open Refined.Clearance (Family)
open Refined.Dyadic (Original Spaced step)
open Refined.Piece (Edge edge)

variable {p q t u κ s a r : ℝ} {k N j n : ℕ} {z e : ℂ}
    {i : ℂ × ℝ} {b : Bool}

local notation "w" => Fan.width k N
local notation "e₀" => point (angle k N j)
local notation "R₀" => multiplier t
local notation "C₀" => origin q span w u t e₀
local notation "r₀" => radius span w u t
local notation "O" => ball C₀ r₀
local notation "A" => ball C₀ (r₀+u/256)
local notation "E" => piece k p q N j true b t
local notation "K" => support k N p q u t κ j
local notation "I₀" => Ioo (1:ℝ) 2

variable {m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {A₀ ε : ℝ}

local notation "ρ" => Dome.ratio span (1/16)

namespace Prepared

variable (g : Prepared k N p q u t κ a m)
include g

theorem cut (hj : j < count k N) (hn : m ≤ n) (b : Bool)
    {X Y Z : Set ℂ}
    (h : Section.Cut (envelope κ) (piece k p q N j true b t)
      (2*step a n) (step a n) X Y Z) : Dyadic.Small 45 (step a n) 20 X Y Z := by
  have hf := g.basic hj
  have ht := Dyadic.small (g.original hj b) g.ratio (g.spaced j hj n hn)
    (Dyadic.pos g.positive_time n) (by linarith only [g.basis.narrow,g.fine hn])
    (by norm_num : (12:ℝ) ≤ 20) (fun i hi => ⟨(g.bound hi).trans (by norm_num),hf.upper i hi⟩) h
  obtain ⟨L,hL⟩ := ht.circles
  have h₀ := hf.count
  have h₁ := hL.count
  exact ⟨ht.open₀,ht.open₁,ht.open₂,ht.inside,ht.left,ht.right,ht.far,ht.size,
    L,by omega,hL.centers,hL.inner,hL.gap,hL.covers⟩

theorem plan (net : Seamless M) (hA : 0 ≤ A₀)
    (h : ∀ s ∈ Ioo (0:ℝ) ε, Lever.Local M Ω 45 s 20 A₀)
    (he : u < ε) (hj : j < count k N) (b : Bool) :
    Series.Plan M Ω (M A) κ a (piece k p q N j true b t) O
      m 45 (u/512) A₀ 20 (1000000*u) := by
  have hu := g.basis.positive
  have hs (n : ℕ) (hn : m ≤ n) : step a (n+1) ≤ u := by
    linarith only [hu,g.fine (Nat.le_succ_of_le hn)]
  exact ⟨g.positive_time,g.available _,by positivity,hA,by positivity,g.space net,g.fine le_rfl,
    fun n hn => h _ ⟨Dyadic.pos g.positive_time _,(hs n hn).trans_lt he⟩,
    fun n hn => g.short hj b (Dyadic.pos g.positive_time _) (hs n hn),
    fun _ hn _ _ _ => g.cut hj (Nat.le_succ_of_le hn) b⟩

end Prepared

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
