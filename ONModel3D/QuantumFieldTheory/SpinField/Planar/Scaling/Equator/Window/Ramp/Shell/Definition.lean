module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Cube

/-! Finite boxes with one independently integrated height in
each of several concentric shells. The panel can include additional
fixed entries and readings of pinned spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian White
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

open Filter
open scoped ENNReal

/-- Shells are open at the inner radius and closed at the outer one. -/
def InBand (y : Site) (R : ℕ) (a b : ℝ) (z : Site) : Prop :=
  a * R < ‖z - y‖ ∧ ‖z - y‖ ≤ b * R

def Middle (y : Site) (R : ℕ) (a b : ℝ) (z : Site) : Prop :=
  InBand y R ((2 * a + b) / 3) ((a + 2 * b) / 3) z

structure Layout {n : ℕ} (δ : ℝ) (a b : Fin n → ℝ) : Prop where
  first : ∀ i, 1 + δ ≤ a i
  width : ∀ i, a i + δ ≤ b i
  last : ∀ i, b i + δ ≤ (8:ℝ) / 5
  order : ∀ i j, i < j → b i ≤ a j

/-- All weights here are physical precisions multiplied by the
susceptibility at B. S is fixed throughout the height integral. -/
structure Motion {n : ℕ} (M L : ℝ) (y : Site) (R : ℕ) (a b : Fin n → ℝ)
    (S : Finset Site) (d : Site → Fin n → ℝ) (Y : (Fin n → ℝ) → Panel) : Prop where
  support : ∀ u ∈ cube (Fin n), (Y u).support = S
  bound : ∀ u ∈ cube (Fin n), ∀ z ∈ S, (Y u).weight z ∈ Set.Icc 0 (M * L)
  sign : ∀ z ∈ S, ∀ i, 0 ≤ d z i
  fixed : ∀ z ∈ S, ∀ i, ¬ InBand y R (a i) (b i) z → d z i = 0
  lower : ∀ i z, Middle y R (a i) (b i) z → z ∈ S ∧ L / M ≤ d z i
  affine : ∀ u ∈ cube (Fin n), ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ S,
    (Y (Function.update u i t)).weight z = (Y u).weight z + (t - u i) * d z i

/-- A bound with both radius units, the original width and twice
the width. The power of m is independent of the collar thickness. -/
def Average (ν : Channel.State) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ (y : Site) (σ : Channel.Field) (q : ℕ), (q = 1 ∨ q = 2) →
      ∀ L : ℝ, m ≤ L → L ≤ m ^ 3 →
      ∀ (P Q J S : Finset Site), P ⊆ move y (box (q * B)) →
        Disjoint Q (move y (box ⌊(8:ℝ) / 5 * (q * B : ℕ)⌋₊)) →
        Q ⊆ move y (box (7 * B)) → J ⊆ move y (box (7 * B)) →
        (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect) →
        S ⊆ move y (box (7 * B)) →
      ∀ (a b : Fin n → ℝ) (d : Site → Fin n → ℝ) (Y : (Fin n → ℝ) → Panel),
        Layout δ a b → Motion M L y (q * B) a b S d Y →
        let μ := volumeLaw betaChi (move y (box (20 * B))) 0 σ
        (∫⁻ u in cube (Fin n), ENNReal.ofReal
          (cmi (White.H μ (boxSum ν B)) (truth P) (truth J ∪ (Y u).read) (truth Q))) ≤
          ENNReal.ofReal (C / m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
