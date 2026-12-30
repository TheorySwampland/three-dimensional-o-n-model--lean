module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample

/-! One panel on a finite family of cubes. It must screen the two sides
of any covered separator, both under the free state and eventually in
every sufficiently large finite cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen

open MeasureTheory Filter Finset StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum)
open Equator.Window
open Ramp (Panel Label truth sites)
open UniqueCFT.Entropy (cmi)
open Planar.Recovery.Block (Cover.bounded)
open Planar.Recovery.Block.Screen (clip cost region wall Separates)

def Offer : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ L θ : ℝ, 0 < L ∧ 0 < θ ∧
    ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ) * Thermal.m β ≤ θ →
    ∀ T : Finset Site, T.card ≤ m → Cover.bounded T r →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ c ∈ T, ∀ U ⊆ T,
        cost (XY.freeLaw β (move c (box (20*r)))) (boxSum (XY.freeState β) r) c r
          (region U r ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤ ε

def Transfer : Prop :=
  ∃ M θ : ℝ, 0 < M ∧ 0 < θ ∧ ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band,
    (r:ℝ)*Thermal.m β ≤ θ → ∀ (c : Site) (J : Finset Site), J ⊆ move c (box (2*r)) →
    ∀ Y : Panel, Y.support ⊆ move c (box (2*r)) → (∀ x ∈ Y.support, 0 ≤ Y.weight x) →
    ∀ ν : Ramp.Channel.State, (ν = XY.freeState β ∨ ∃ n, ν = sample β n ∧
      move c (box (40*r)) ⊆ box n) →
      cost ν (boxSum (XY.freeState β) r) c r J Y ≤
        M * cost (XY.freeLaw β (move c (box (20*r)))) (boxSum (XY.freeState β) r) c r J Y

def Uniform : Prop :=
  ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ L θ : ℝ, 0 < L ∧ 0 < θ ∧
    ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ θ →
    ∀ T : Finset Site, T.card ≤ m → Cover.bounded T r →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ A B D : Finset Site, Separates T r A B D →
        cmi (Ramp.White.H (XY.freeState β) (boxSum (XY.freeState β) r))
          (truth B) Y.read (truth A) ≤ ε ∧
        ∀ᶠ n : ℕ in atTop, cmi (Ramp.White.H (sample β n) (boxSum (XY.freeState β) r))
          (truth B) Y.read (truth A) ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen
end
