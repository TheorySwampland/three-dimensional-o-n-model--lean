module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Combine

/-! Move one actual terminal row from its local disk to the
normalized physical disk. The sector bound survives the enlarged
support and the vacuum-preserving motion. -/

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

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {U : Motion H} {C d : ℝ} {K₀ : Submodule ℂ H} {x : H}
local notation "s₀" => step a m

variable [K₀.HasOrthogonalProjection] {X : ℕ → H}
    {B : VonNeumannAlgebra H} {V : Motion H} {F : H → ℝ}

theorem Bound.move (h : Bound M Ω K₀ ε C) (f : Reservoir.Charts M Ω U K₀ d)
    (g : Prepared k N p q u t κ a m) (he : u < ε) (hj : j < count k N)
    (hn : m ≤ n) (b : Bool)
    {i : Cyclic (M A) Ω} {v : Cyclic (M A).commutant Ω}
    (hX : ∀ n ≥ m, Series.Sample i v M κ (step a n) (piece k p q N j true b t) O
      (M ∅) (M (piece k p q N j true b t)) (M O) (X n))
    (hr : Price.Actual i v F (X n))
    {r : Cyclic B Ω} {s : Cyclic B.commutant Ω} (hb : Nest.Reduces r s K₀)
    (hv : V Ω = Ω) (h₁ : ∀ z ∈ K₀, V z ∈ K₀) (h₂ : ∀ z ∈ K₀, V.symm z ∈ K₀)
    (hi : conjugate V (M A) ≤ B) :
    Price.Projected r s K₀ V F (C * Log.loss u 30) := by
  have hd := Nest.reduces f C₀ (add_pos g.base_pos (div_pos g.basis.positive
    (show (0:ℝ) < 256 by norm_num))) i v
  refine Price.push hd hb hv h₁ h₂ hi hr (fun z hz he' => ?_)
  rw [← Quest.tested hz]
  exact (norm_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) he').trans
    (h g he hj hn b hX))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
