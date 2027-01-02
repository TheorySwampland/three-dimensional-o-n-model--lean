module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Fixed

/-! The canonical local expression on the full sector agrees
with the common finite valuation at every exterior preparation,
including zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

open Cell (envelope)
open Subchart (clip single)
open Twist.Mesh (outside mass)

variable {κ p q u t b a δ : ℝ} {k N : ℕ}
    {f : H → Finset (Finset ι) → ℝ}

local notation "A₀" => envelope κ
local notation "T₀" => (O \ closure I)
local notation "D₀" => clip V D
local notation "E₀" => Echo.weight (single M Ω κ b E T₀ D (M I) (M E) (M O))

def fee (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ b : ℝ) (D : ι → Set ℂ)
    (I E O : Set ℂ) :=
  Echo.weight (single M Ω κ b E (O \ closure I) D (M I) (M E) (M O))

variable [TopologicalSpace.SeparableSpace H]

theorem Fixed.mass (w : Fixed M Ω κ b D (Exact.outer q u t) I E O)
    (r : Mesh.Row M Ω k N p q u t b (clip (Exact.outer q u t) D) f)
    (he : E ⊆ ball 0 q) (hx : Blend.Prepared (Mesh.outside M u) Ω x) :
    fee M Ω κ b D I E O x =
      Mesh.mass M Ω (Exact.outer q u t) b (clip (Exact.outer q u t) D) f x E := by
  rw [fee,Echo.weight,Mesh.mass,w.paired (r.table _ hx) he]
  by_cases hz : x = 0
  · simp [hz]
  rw [Local.ray,ite_eq_right hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
