module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The uniform bound on all terminal magnetic rows combines the
ordinary fixed-ratio budget, the first mesh, and the summable tail. -/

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


variable {m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {A₀ ε : ℝ}


open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {U : Motion H} {C d : ℝ} {K₀ : Submodule ℂ H} {x : H}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarRigid)
open Read.Dyadic (Regional)

def Bound (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (ε C : ℝ) : Prop :=
  ∀ {k N j m n : ℕ} {p q u t κ a : ℝ}, Prepared k N p q u t κ a m → u < ε →
    j < count k N → m ≤ n → ∀ b : Bool,
    let E := piece k p q N j true b t
    let O := hood k N q u t j
    let A := enlarged k N q u t j
    ∀ {i : Cyclic (M A) Ω} {v : Cyclic (M A).commutant Ω} {X : ℕ → H},
    (∀ l ≥ m, Series.Sample i v M κ (step a l) E O (M ∅) (M E) (M O) (X l)) →
    ‖K.starProjection (X n)‖ ≤ C * Log.loss u 30

variable [TopologicalSpace.SeparableSpace H] [K₀.HasOrthogonalProjection] {G : Ground H}
local notation "D" => planeNet G.net

theorem uniform (p₀ : Mesh.Input D G.vacuum) (f : Reservoir.Charts D G.vacuum U K₀ d)
    (hc : Corner.Circles G) (hr : Regional G) (hd : Cell.Dilates G) (ht : PlanarRigid G.vacuum D) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ Bound D G.vacuum K₀ ε C := by
  obtain ⟨C,hC,h₀⟩ := Band.uniform p₀ hc hr hd ht ratio_mem
  obtain ⟨ε,A₀,hε,hA,h₁⟩ := First.uniform p₀.net p₀.detects
  obtain ⟨A₁,η,hB,hη,h₂⟩ := Lever.uniform p₀.net p₀.detects 45 (by norm_num : (12:ℝ) ≤ 20)
  refine ⟨min ε η,initial C A₀ + later A₁ d,lt_min hε hη,
    add_nonneg (initial_nonneg hC hA.le) (later_nonneg hB d),?_⟩
  intro k N j m n p q u t κ a g he hj hn b
  dsimp only
  intro i v X hx
  obtain ⟨hx',hy'⟩ := lt_min_iff.mp he
  have hb := h₀ _ _ g.base_pos _ (g.fit (j := j) (b := b))
  have hh := g.initial_bound p₀ f hA.le h₁ hx' hj b hC hb (hx m le_rfl)
  exact g.control p₀ f hB h₂ hy' hj b hx hh hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
