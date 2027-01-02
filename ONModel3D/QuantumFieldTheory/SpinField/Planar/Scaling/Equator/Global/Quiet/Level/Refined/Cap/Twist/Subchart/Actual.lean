module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Weight
import Mathlib.Tactic.Positivity

/-! One full-sector actual row on every fixed partition.
The same vector supplies the complex pairing with every normalized
paired state and every intrinsic primitive chosen for that state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart

open Set Metric
open Refined.Cell (tile algebra pack index Resolves Fine)
open Refined.Transverse (Circles)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {A V E T : Set ℂ} {r b u : ℝ} {j : Finset ι} {S : Finset (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {f : Finset (Finset ι) → ℝ}

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace

variable {P Q R L : VonNeumannAlgebra H} {a : H} {U : Motion H}

def single (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (u b : ℝ) (E T : Set ℂ)
    (D : ι → Set ℂ) (P Q R : VonNeumannAlgebra H) (x : H) :=
  Window.head P Q R M x Ω + Survey.value M Ω u b E T D x

structure Reads (h : Cyclic L Ω) (v : Cyclic L.commutant Ω) (M : Set ℂ → VonNeumannAlgebra H)
    (u b : ℝ) (E T : Set ℂ) (D : ι → Set ℂ) (P Q R : VonNeumannAlgebra H) (w : H) : Prop where
  actual : Twist.Price.Actual h v (Echo.weight (single M Ω u b E T D P Q R)) w
  read : ∀ x a, Quarter.Pairs h v x a 1 → ‖x‖ = 1 → ∀ f, Window.Measurement M x Ω u b E T D f →
    ⟪w,a⟫_ℂ = ((Window.head P Q R M x Ω + Window.read u b E D f : ℝ) : ℂ)

theorem Frame.actual [TopologicalSpace.SeparableSpace H] (w : Frame M Ω u b D E T L)
    (h : Cyclic L Ω) (v : Cyclic L.commutant Ω)
    (hf : U Ω = Ω) (hl : conjugate U L = L) (hm : ∀ E, conjugate U (M E) = M E)
    (l : Local.Ladder P Q R Ω) (k : Belt.Paid Ω P Q R) (hi : R ≤ L) (ha : M ∅ ≤ P)
    (hd : Apart (M ∅) Q) (hp : Rail.Prices P Q R Ω)
    (h₁ : conjugate U P = P) (h₂ : conjugate U Q = Q) (h₃ : conjugate U R = R) :
    ∃ z, Reads h v M u b E T D P Q R z := by
  have he := w.chart.net.planar.matrix ∅ isOpen_empty Bornology.isBounded_empty
  obtain ⟨C,hC,hc⟩ := Head.weighted w.bounded.vacuum l k hi ha hd he hp h v hf hl
    h₁ h₂ h₃ (hm _)
  obtain ⟨B,hB,hb⟩ := w.fixed h v hf hl hm
  have hs : Signal.Estimate h v U ⊤ (single M Ω u b E T D P Q R) (C+B) := by
    intro β inst y z c hn hy hz
    simp only [single,mul_add,Finset.sum_add_distrib,add_mul]
    exact (abs_add_le ..).trans (add_le_add (hc c hn hy) (hb c hn hy hz))
  obtain ⟨z,_,hz⟩ := hs.represents (by positivity) w.bounded.vacuum.unit
  refine ⟨z,Twist.Price.represent hz,fun y a hg hy f hF => ?_⟩
  rw [hz.reads y a hg hy Submodule.mem_top,single,Survey.eq hF]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart
end
