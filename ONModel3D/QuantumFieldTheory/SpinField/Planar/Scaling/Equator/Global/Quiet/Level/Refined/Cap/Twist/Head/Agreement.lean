module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Result
import Mathlib.Tactic.Linarith

/-! The two physical algebras enclose the same annulus. The opposite readings therefore agree on each tangent prepared in both collars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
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

open UniqueCFT.Modular (Cyclic)

omit [TopologicalSpace.SeparableSpace H] in
theorem cyclic (m : State G y s) (c : ℂ) (hb : 0 < b) :
    Cyclic (W (ball c b)) G.vacuum ∧ Cyclic (W (ball c b)).commutant G.vacuum := by
  obtain ⟨w,_⟩ := m.circles (s • c) (s*b) (mul_pos m.scale hb)
  rw [Scalar.position m.scale]
  exact ⟨w.1,w.2⟩

theorem agreement (m : State G y s) (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (g : Pair W κ c b δ i o) (hr' : r ∈ Ioo (0:ℝ) 1) (hgap : 128*δ ≤ b-b*r)
    (F : H → ℝ) (z : H) (hz : Tangent.Both (W (ball c (b*r))) (W (ball c (b/r))) z G.vacuum) :
    Echo.value (fun x => Window.rear W x G.vacuum c b i o + F x) G.vacuum z =
      Echo.value (fun x => Window.front W x G.vacuum c b i o + F x) G.vacuum z := by
  have hi : b*r ≤ i := by linarith only [g.left.2,hgap,g.step]
  have ho : o ≤ b/r := by
    rw [le_div_iff₀ hr'.1]
    linarith only [g.right.2,hgap,g.step,mul_le_of_le_one_right
      (sub_nonneg.mpr g.cuts.upper.le) hr'.2.le]
  have hm := (m.net.placed m.scale).planar
  have ht : Tangent.Both (W (ball c i)) (W (ball c o)) z G.vacuum :=
    ⟨Tangent.mono hz.1 (hm.isotone (ball_subset_ball ho)),
      Tangent.mono hz.2 (anti (hm.isotone (ball_subset_ball hi)))⟩
  exact (Central.common m hr hΩ g ht
    (F := fun x => Window.front W x G.vacuum c b i o + F x)
    (J := fun x => Window.rear W x G.vacuum c b i o + F x)
    (fun _ => add_sub_add_right_eq_sub ..)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
