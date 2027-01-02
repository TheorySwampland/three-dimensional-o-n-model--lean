module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Actual
import Mathlib.Tactic.Linarith

/-! Initialize every terminal piece at the first admissible
mesh. An arbitrary later choice of labels is allowed for each
finer physical measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union

open Set Metric
open Refined.Cell (envelope Resolves tile)
open Refined.Transverse (Circles)
open Refined.Refinement (Extends joined combined)
open Twist.Mesh (Input Listing)
open Twist.Subchart (Display clip)

variable {ι η : Type} [DecidableEq ι] [Fintype ι] [DecidableEq η] [Fintype η]
    {D : ι → Set ℂ} {L : η → Set ℂ} {V E : Set ℂ}
    {κ s p q u t a : ℝ} {k N n j m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {i o δ R : Bool → ℝ}

local notation "A₀" => envelope κ
local notation "V₀" => Exact.outer q u t

open Fence (hood enlarged)
open Twist.Fan (angle)
open Refined.Dyadic (step)
variable {b : Bool}

local notation "E₀" => ball (0:ℂ) (rad p q b)
local notation "I₀" => ball (0:ℂ) (i b)
local notation "O₀" => ball (0:ℂ) (o b)
local notation "E₁" => Exact.piece k p q N j true b t
local notation "O" => hood k N q u t j
local notation "A" => enlarged k N q u t j
local notation "W" => clip V₀ D
local notation "s₀" => step a n

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Loop.Time Filter

variable {G : Ground H} {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {K : Submodule ℂ H} {U : Motion H} {d : ℝ}

local notation "M₀" => planeNet G.net
local notation "g₀" => Dome.Chart M₀ k N p q u t (1/16) Fence.span i

variable [TopologicalSpace.SeparableSpace H] {C : ℝ}

theorem leaf (m₀ : Input M Ω) (f : Reservoir.Charts M Ω U K d)
    (g : Fence.Layout k N p q u t κ)
    (w : Layer.Fixed M Ω κ s D V₀ ∅ E₁ O)
    (hs : 100*s ≤ u/512) (hc : 0 ≤ C) (hr : Band.Budget (M O) Ω (M O).commutant (M E₁) C)
    (u₀ : Cyclic (M A) Ω) (v₀ : Cyclic (M A).commutant Ω) :
    ∃ y, Price.Actual u₀ v₀ (Layer.leafFee M Ω κ s D k N p q t (hood k N q u t) j b) y ∧
      Series.Sample u₀ v₀ M κ s E₁ O (M ∅) (M E₁) (M O) y := by
  have hu := g.basis.positive
  have hg := g.gap_disk (j := j) (b := b)
  obtain ⟨hi,hp⟩ := Band.empty m₀ hg ((g.path j b).nonempty t g.index) hc hr
  have hl : O ⊆ A := ball_subset_ball (le_add_of_nonneg_right
    (div_pos hu (show (0:ℝ) < 256 by norm_num)).le)
  have hb (x : ℂ) (hx : x ∈ O) : M (ball x (2*(s/8))) ≤ M A :=
    (m₀.net.planar.isotone (ball_subset_ball (by linarith only [w.step,hs]))).trans
      (g.space m₀.net _ (subset_closure hx))
  have hh := actual m₀ f w hi hg u₀ v₀ (f.motion _) (m₀.net.planar.isotone hl) hb hp
  rw [closure_empty,sdiff_empty] at hh
  exact hh

def Samples (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ a : ℝ) (m : ℕ)
    (E T L : Set ℂ) (F : ℕ → H → ℝ) : Prop :=
  ∃ (i : Cyclic (M L) Ω) (v : Cyclic (M L).commutant Ω) (X : ℕ → H),
    ∀ n ≥ m, Price.Actual i v (F n) (X n) ∧
      Series.Sample i v M κ (step a n) E T (M ∅) (M E) (M T) (X n)

theorem samples (m₀ : Input M Ω) (f : Reservoir.Charts M Ω U K d)
    (g : Fence.Prepared k N p q u t κ a m)
    (hc : 0 ≤ C) (hr : Band.Budget (M O) Ω (M O).commutant (M E₁) C)
    {F : ℕ → H → ℝ}
    (w : ∀ n ≥ m, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : ι → Set ℂ),
      Layer.Fixed M Ω κ (step a n) D V₀ ∅ E₁ O ∧
      F n = Layer.leafFee M Ω κ (step a n) D k N p q t (hood k N q u t) j b) :
    Samples M Ω κ a m E₁ O A F := by
  classical
  have hu := g.basis.positive
  have hp := add_pos g.base_pos (div_pos hu (show (0:ℝ) < 256 by norm_num))
  obtain ⟨_,_,_,_,_,_,_,⟨z⟩⟩ := f.all
    (Dome.origin q Fence.span (Fan.width k N) u t (Fan.point (angle k N j))) _ hp
  let i := z.base.cyclic
  let v := z.base.dual
  let P (n : ℕ) (y : H) := Price.Actual i v (F n) y ∧
    Series.Sample i v M κ (step a n) E₁ O (M ∅) (M E₁) (M O) y
  have hh (n : ℕ) (hn : m ≤ n) : ∃ y, P n y := by
    obtain ⟨_,_,_,D,w,hw⟩ := w n hn
    unfold P
    rw [hw]
    exact leaf m₀ f g.toLayout w (g.fine hn) hc hr i v
  exact ⟨i,v,fun n => Classical.epsilon (P n),fun n hn => Classical.epsilon_spec (hh n hn)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
