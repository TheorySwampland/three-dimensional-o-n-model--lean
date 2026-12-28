module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Definition

/-! Uniform estimates for the reflected square on dyadic pairs in a
mass window. Each pair uses its own temperature and both harmonics at
that temperature. The threshold for the inner radius is uniform. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter StatisticalMechanics.PhaseDiagram
open Collision.Fusion (Slope GoodAt A B M Window)
open Collision.Fusion.Estimate (Apart ChargesAt far excess unit H)

structure Pair (D : ℝ) (ρ : Slope) (C : ℝ) (β : Band) (i j : ℕ) : Prop where
  separated : i + 10 ≤ j
  window : (2 : ℝ)^j * m β ≤ D
  records : GoodAt ρ (XY.freeState β) C i j

def Patch (D : ℝ) (ρ : Slope) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ δ c K : ℝ, 0 < δ ∧ 0 < c ∧ 0 < K ∧ ∀ᶠ i : ℕ in atTop,
    ∀ (β : Band) (j : ℕ), Pair D ρ C β i j →
      ∃ U V Y : Finset Site,
        δ * ((2:ℝ)^i)^3 ≤ U.card ∧ δ * ((2:ℝ)^i)^3 ≤ V.card ∧
        δ * ((2:ℝ)^i)^3 ≤ Y.card ∧
        ∀ u ∈ U, ∀ v ∈ V, Apart (2^i) δ u v Y ∧
          ∀ y ∈ Y, c * (A (XY.freeState β) (2^i) * B (XY.freeState β) (2^j)^2) ≤
            excess (XY.freeState β) (far (2^j)) u v y +
              K * unit (XY.freeState β) (2^i) (2^j) * H (XY.freeState β) (far (2^j)) y u

def Triple (D : ℝ) (ρ : Slope) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ i : ℕ in atTop,
    ∀ (β : Band) (j : ℕ), Pair D ρ C β i j → ∀ u v Y, Apart (2^i) δ u v Y →
      ChargesAt ρ (XY.freeState β) (far (2^j)) u v Y (2^i)
        (K * (A (XY.freeState β) (2^j) * B (XY.freeState β) (2^j)) *
          (((2:ℝ)^i)^(ρ.val:ℝ) * unit (XY.freeState β) (2^i) (2^j))^3)

def TwoScale (D : ℝ) (ρ : Slope) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
    ∀ (β : Band) (j : ℕ), Pair D ρ C β i j → ∀ w, Window (2^i) w →
      c * A (XY.freeState β) (2^j)^2 ≤ M (XY.freeState β) (2^i) (2^j) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
