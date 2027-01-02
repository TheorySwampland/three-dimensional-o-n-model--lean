module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Cost.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Atlas.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combining the two readings uses a common grid and a common preparation. The quadratic comparison price is absorbed in the thirty-fifth power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

open Refined.Congruence (Catalog source straight list)
open Refined.Boundary (multiplier)
open Atlas (borders)
variable {R P r : ℝ} {K : Finset (ℂ × ℝ)} {Y : H →L[ℂ] H}

def total (P C : ℝ) := P * multiplier 40 40 * 2 + coefficient C

theorem total_pos (hP : 0 < P) (hC : 0 ≤ C) : 0 < total P C := by
  have h := Boundary.multiplier_pos 40 40
  exact add_pos (by positivity) (positive hC)

theorem combine (h : Fit.Program M Ω (3*16) C a) (hC : 0 ≤ C)
    (q : Atlas.Bill M Ω u c b a P R K) (hP : 0 < P)
    (hp : Pair M u c b δ i o) (hs : 64*δ ≤ 1) (hδ : 2*a ≤ δ)
    (hd : d ∈ Icc a (2*a))
    (w : Measurement M (Y Ω) Ω u a E₀ T₀ D f)
    (hi : Resolves (envelope u) D (ball c i)) (ho : Resolves (envelope u) D (ball c o))
    (hw : Local.Room M T₀ B a) (hm : Section.Radials (envelope u) D d)
    (k : Catalog a 12 (source (borders u c b i o) d))
    (l : Catalog a R (list K straight a d))
    (hr : 1 ≤ r) (hy : Y ∈ B.commutant) (hn : ‖Y‖ ≤ Real.exp r) (hx : ‖Y Ω‖ = 1) :
    |Window.read u a E₀ D f| ≤ total P C * (1/a)^35 * r^31 := by
  have w' := Local.coarser w hp hδ hd hm
  have h₁ := q _ _ _ _ hp hw _ hd l _ hr _ hy hn hx w w'
  have h₂ := edge h hC hp hs w.step hd.1 w' hi ho hw k hr hy hn hx
  have h₃ := pow_le_pow_right₀ (reciprocal w.step (by linarith only [w.small])) (by decide : 2 ≤ 35)
  have h₄ := Boundary.multiplier_pos 40 40
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ P * multiplier 40 40 * 2 by positivity)
  have h₆ := h₁.trans (mul_le_mul_of_nonneg_right h₅ (by positivity))
  rw [total,add_mul,add_mul]
  have h₇ := (abs_sub_abs_le_abs_sub _ _).trans h₆
  linarith only [h₂,h₇]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Cost
end
