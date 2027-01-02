module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Head.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Result
import Mathlib.Tactic.Linarith

/-! The finite form is common to the two readings. Their approximation price and equality on the common tangent use the actual pair selected at the coarser step. -/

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

theorem joint (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum κ)
    (ht : t ∈ Ioo (1:ℝ) 2) (hTarget : Target W κ c b) (ha : Select.Aligned κ t (ball c b)) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ᶠ N in atTop, ∀ i o, Pair W κ c b (step t N) i o →
      ∀ r ∈ Ioo (0:ℝ) 1, 128*step t N ≤ b-b*r → ∀ n : ℕ, N+2 ≤ n →
      ∃ F, Survey.Face G y s κ c b (step t N) i o (step t n) (W (ball c (b/r))) F ∧
        Survey.Face G y s κ c b (step t N) i o (step t n) (W (ball c (b*r))).commutant F ∧
        Fast.Test (W (ball c (b/r))) G.vacuum
          (fun x => Window.front W x G.vacuum c b i o + F x) (Z^n) 31 ∧
        Fast.Test (W (ball c (b*r))).commutant G.vacuum
          (fun x => Window.rear W x G.vacuum c b i o + F x) (Z^n) 31 ∧
        Cyclic (W (ball c (b*r))) G.vacuum ∧ Cyclic (W (ball c (b*r))).commutant G.vacuum ∧
        Cyclic (W (ball c (b/r))) G.vacuum ∧ Cyclic (W (ball c (b/r))).commutant G.vacuum ∧
        ∀ z, Tangent.Both (W (ball c (b*r))) (W (ball c (b/r))) z G.vacuum →
          Echo.value (fun x => Window.rear W x G.vacuum c b i o + F x) G.vacuum z =
          Echo.value (fun x => Window.front W x G.vacuum c b i o + F x) G.vacuum z := by
  obtain ⟨C,hC,h₁⟩ := uniform m hr hΩ hy ho hTarget ht
  obtain ⟨D,hD,h₂⟩ := Twist.Belt.growth m hr hΩ hy ho ht hTarget ha
  refine ⟨2*max C D,by linarith only [hC,le_max_left C D],?_⟩
  filter_upwards [h₁,h₂] with N hp hq i o g r hr' hd n hn
  obtain ⟨x,y⟩ := hp i o g r hr' hd
  obtain ⟨F,hf,hg,hx,hy⟩ := hq i o g r hr' hd n hn
  obtain ⟨a,b'⟩ := cyclic m c (mul_pos hTarget.positive hr'.1)
  obtain ⟨e,f⟩ := cyclic m c (div_pos hTarget.positive hr'.1)
  exact ⟨F,hf,hg,combine hC hD hn x hx,combine hC hD hn y hy,
    a,b',e,f,agreement m hr hΩ g hr' hd F⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Head
end
