module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Rings
import Mathlib.Tactic.Linarith

/-! One geometric price covers every admissible pair of auxiliary circles and every reciprocal choice of the two enclosing algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)
open Refined.Blend (Growth)
open scoped Topology ENNReal Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {P Q R X L B : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {p c : ℂ} {s t a b r i o d C ε : ℝ}

local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Cap.Belt (Paid gaps)

open Refined.Surface (State)
open Refined.Dyadic (step)
variable [TopologicalSpace.SeparableSpace H] {κ δ : ℝ}

theorem uniform (m : State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum κ)
    (h : Target W κ c b) (ht : t ∈ Ioo (1:ℝ) 2) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ n in atTop, ∀ i o : ℝ, Pair W κ c b (step t n) i o →
      ∀ r ∈ Ioo (0:ℝ) 1, 128*step t n ≤ b-b*r →
        Fast.Test (W (ball c (b/r))) G.vacuum
          (fun x => Window.front W x G.vacuum c b i o) (Z^n) 31 ∧
        Fast.Test (W (ball c (b*r))).commutant G.vacuum
          (fun x => Window.rear W x G.vacuum c b i o) (Z^n) 31 := by
  obtain ⟨Z,hZ,hz⟩ := rings m.net m.circles hr m.scale c h.positive (zero_lt_one.trans ht.1)
    (κ := κ)
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hz] with n hn i o g r hr' hgap
  have hi : b*r ≤ i := by linarith only [g.left.2,hgap,g.step]
  have he : o ≤ b/r := by
    rw [le_div_iff₀ hr'.1]
    linarith only [g.right.2,hgap,g.step,mul_le_of_le_one_right
      (sub_nonneg.mpr g.cuts.upper.le) hr'.2.le]
  have hm := (m.net.placed m.scale).planar
  exact test m hr hΩ hy ho g (hn _ _ g).1 (hn _ _ g).2
    (hm.isotone (ball_subset_ball he)) (anti (hm.isotone (ball_subset_ball hi)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
