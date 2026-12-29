module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Aligned

/-! The signed private direction and the old expected input both use
the actual lattice columns and the translation of each child cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open Critical StatisticalMechanics Recovery.Layer.Match Recovery.Letter
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
local notation "Ω" => SpinConfiguration 2

def rows {A : Type} (l m : ℕ) (V : Ω → A → ℝ) (σ : Ω) (j : ↥(box m)) : A → ℝ :=
  V (StatisticalMechanics.shift (center 0 l j.val) σ)

def marker {A : Type} [Fintype A] (V : Ω → A × Tag.Bits → ℝ)
    (a : Fin 2) (σ : Ω) : ℝ :=
  ∑ b, V σ b * Tag.mark a b

theorem direction_eq {A J : Type} [Fintype A]
    (l m : ℕ) (w : J → Site → ℝ) (j : J → Fin 2) (z : ℝ)
    (V : Ω → A × Tag.Bits → ℝ) (σ : Ω) :
    direction (rows l m V σ) (Noise.column (Noise.scaled m w z) (Tag.mark ∘ j)) =
      Gain.collect l m w z (marker V ∘ j) σ := by
  funext a
  rw [direction_column]
  simp only [Noise.scaled,rows,Gain.collect,marker,cell,Function.comp_apply,mul_assoc]
  exact Finset.sum_coe_sort (box m) (fun i =>
    w a i * (z * ∑ b, V (StatisticalMechanics.shift (center 0 l i) σ) b * Tag.mark (j a) b))

theorem collect_eq {J : Type} (l m : ℕ) (w : J → Site → ℝ) (j : J → Fin 2) (z : ℝ)
    (Y : Fin 2 → Observable) :
    Gain.collect l m w z (Y ∘ j) = Noise.average 0 l m Y z w j 0 := by
  funext σ a
  simp only [Gain.collect,Noise.average,coarse,blend,place,cell,Function.comp_apply,
    center,smul_zero,add_zero]

theorem expected_eq {A J : Type} [Fintype A] [Fintype J]
    {l : ℕ} {P : Sensor (A × Tag.Bits) 0 l} (hP : Tag.Aligned l P.read)
    (m : ℕ) (w : J → Site → ℝ) (j : J → Fin 2) (z : ℝ) (σ : Ω) :
    Noise.expected (Noise.laws P m 0 σ) (Noise.column (Noise.scaled m w z) (Tag.mark ∘ j)) =
      Gain.collect l m w z (Tag.average P ∘ j) σ := by
  rw [Noise.expected_eq hP.marker m z w j 0 σ,← collect_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
