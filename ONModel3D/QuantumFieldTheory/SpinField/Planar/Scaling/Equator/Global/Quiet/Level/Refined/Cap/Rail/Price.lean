module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Transfer
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity

/-! Each ordered triple of nested disks has all three exterior
prices, with either orientation, at every physical chart scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Read.Cut (outer)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {p c : ℂ} {r b d s : ℝ}

local notation "M₀" => planeNet G.net

open scoped Pointwise

theorem Budget.mono (h : Budget L Ω X P) (hl : L ≤ R) : Budget R Ω X P := by
  obtain ⟨C,hC,hh⟩ := h
  exact ⟨C,hC,fun s hs Y hy => hh s hs Y (anti hl hy)⟩

structure Prices (P Q R : VonNeumannAlgebra H) (Ω : H) : Prop where
  inner : Budget Q Ω Q.commutant P
  outer : Budget R Ω R.commutant Q
  full : Budget R Ω R.commutant P

def Rings (W : Set ℂ → VonNeumannAlgebra H) (Ω : H) : Prop :=
  ∀ p : ℂ, ∀ i b o : ℝ, 0 < i → i < b → b < o →
    Prices (W (ball p i)) (W (ball p b)) (W (ball p o)) Ω ∧
    Prices (W (ball p o)).commutant (W (ball p b)).commutant (W (ball p i)).commutant Ω

theorem rings [TopologicalSpace.SeparableSpace H] (m : Seamless M₀)
    (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G) (hs : 0 < s) :
    Rings (placed M₀ s) G.vacuum := by
  intro p i b o hi hb ho
  have he (a : ℝ) : placed M₀ s (ball p a) = M₀ (ball (s • p) (s*a)) := by
    change M₀ (s • ball p a) = _
    rw [smul_ball hs.ne',Real.norm_of_nonneg hs.le]
  have h₁ := mul_pos hs hi
  have h₂ := mul_lt_mul_of_pos_left hb hs
  have h₃ := mul_lt_mul_of_pos_left ho hs
  rw [he,he,he]
  refine ⟨⟨disk m hc hr _ h₁ h₂,disk m hc hr _ (h₁.trans h₂) h₃,
    disk m hc hr _ h₁ (h₂.trans h₃)⟩,?_⟩
  constructor <;> rw [VonNeumannAlgebra.commutant_commutant]
  · exact reverse m hc hr _ (h₁.trans h₂) h₃
  · exact reverse m hc hr _ h₁ h₂
  exact reverse m hc hr _ h₁ (h₂.trans h₃)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
