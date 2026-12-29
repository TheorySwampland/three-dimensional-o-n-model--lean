module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Decomposition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Output

/-! A local signed change is measured in its own reference cube.
The discrepancy between the exact product rule and the derivative
of the conditional mean costs a vanishing multiple of this budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open StatisticalMechanics

variable {A I : Type} [Fintype A] [Fintype I]

structure Velocity (l : ℕ) (V : Ω → A × Tag.Bits → ℝ) (d : ℝ) : Prop where
  continuous : ∀ a, Continuous (fun σ => V σ a)
  support : ∀ a, DependsOn (fun σ => V σ a) (box l : Set Site)
  zero : ∀ σ, ∑ a, V σ a = 0
  vector : VectorTest (box l) (Private.marker V)
  mean : (∫ σ, ∑ a, |V σ a| ∂(freeCube (reference l)).toMeasure) ≤ d

variable {l m : ℕ} {P : Sensor (A × Tag.Bits) 0 l}
    {V : Ω → A × Tag.Bits → ℝ} {d H W L : ℝ}

theorem Velocity.nonneg (hv : Velocity l V d) : 0 ≤ d :=
  (integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans hv.mean

theorem Velocity.marker_mean (hv : Velocity l V d) (i : Fin 2) :
    (∫ σ, |Private.marker V i σ| ∂(freeCube (reference l)).toMeasure) ≤ d :=
  Private.marker_mean V hv.continuous hv.mean i

theorem Velocity.private_error (hv : Velocity l V d) (hP : Tag.Aligned l P.read)
    (hH : 0 < H) (hp : Pin H) (hm : 1 ≤ m) (hW : 0 ≤ W)
    (w : I → Site → ℝ) (j : I → Fin 2) (T : (I → ℝ) → Law (A × Tag.Bits))
    (hw : ∀ i k, k ∈ box m → |w i k| ≤ W / (width m:ℝ)^3)
    (a : A × Tag.Bits) (hc : Noise.Control (fun x => (T x).mass a) L) (Δ : ℝ) :
    let z := (width m:ℝ)^Δ
    let φ := fun x => (T x).mass a
    let K := Draw.step m Tag.mark z w j T
    let Y := Noise.average 0 l m (Tag.average P) z w j 0
    let Z := collect l m w z (Private.marker V ∘ j)
    (∫ σ, |Private.output m K P V σ a - fderiv ℝ φ (Y σ) (Z σ)|
       ∂(freeCube (reference (combine m l))).toMeasure) ≤
      Private.fee (Fintype.card I) L W Δ m * (H*d) := by
  intro z φ K Y Z
  have hz : 0 ≤ z := by unfold z; positivity
  have hw' (i : I) (k : ↥(box m)) :
      |Noise.scaled m w z i k| ≤ (width m:ℝ)^Δ * (W/(width m:ℝ)^3) := by
    rw [Noise.scaled,abs_mul,abs_of_nonneg hz,mul_comm]
    exact mul_le_mul_of_nonneg_left (hw i k k.property) hz
  have he (y : Word (A × Tag.Bits) m) :
      Noise.input (Noise.column (Noise.scaled m w z) (Tag.mark ∘ j)) y =
        Draw.signals m Tag.mark z w j y :=
    funext fun i => Noise.input_column _ _ y i
  have hs := Private.integrated (freeCube (reference (combine m l))).toMeasure
    (Noise.laws P m 0) (Private.rows l m V) (Noise.scaled m w z) (Tag.mark ∘ j)
    hW hc (Private.rows_zero hv.zero) hw' (fun i b => (Tag.abs_mark (j i) b).le)
    (Private.rows_continuous hv.continuous)
    (Private.row_mean hH hp hm hv.continuous hv.support hv.mean)
  simp only [he,Private.direction_eq,Noise.expected_eq hP.marker] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
