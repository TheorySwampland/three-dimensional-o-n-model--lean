module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Pass

/-! Convergence at a fixed pair of public orientations, with the
same probe normalization at every velocity and both physical roots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Critical.Interaction (Reconstructs Scales)
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open scoped Topology RealInnerProductSpace

variable {ν : Grid.Law} {μ : FieldLaw 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {e : ℕ → Spacing} {ℓ : ℕ → ℝ} {a : Spacing} {c Δ M : ℝ}
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {v w : ℕ → Site} {x y : Point 2}

theorem point (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (e j)) μ)
    (he : Vanishing e) (hn : ∀ᶠ j in atTop, 4 ≤ ℓ j)
    (hℓ : ∀ᶠ j in atTop, (e j).val * ℓ j = a.val)
    (hc : Tendsto (fun j => Mesh.conversion ν z (e j) (ℓ j)) atTop (𝓝 (c * a.val^(Δ-3))))
    (hg : 4 ≤ (k:ℝ)) (hM : 1 ≤ M)
    (hv : Tendsto (fun n => position (e n) (v n)) atTop (𝓝 x))
    (hw : Tendsto (fun n => position (e n) (w n)) atTop (𝓝 y))
    (i j l m : Fin 3) (t u : Grid.Net.Public H) :
    let D := Sensor.table (Limit.window W c) H k hk M Δ a
    Tendsto (fun n => ∫ σ, entry W ν H k (ℓ n) M i j t (v n) σ *
      entry W ν H k (ℓ n) M l m u (w n) σ ∂ν.toMeasure) atTop
      (𝓝 (continuum μ (fun b => if b then D y u else D x t) M
        (fun b => if b then affine (D y) (Grid.entry l m) u else affine (D x) (Grid.entry i j) t))) := by
  intro D
  let V (n : ℕ) (b : Bool) := if b then w n else v n
  let X (b : Bool) := if b then y else x
  let T (b : Bool) := if b then u else t
  let L (b : Bool) := if b then affine (D y) (Grid.entry l m) u else affine (D x) (Grid.entry i j) t
  have ht (b) : Tendsto (fun n => position (e n) (V n b)) atTop (𝓝 (X b)) := by
    cases b
    · exact hv
    exact hw
  have h := Report.Mesh.joint W H k hk hν hS hl he hn hℓ hc hg hM ht T L
  have heq : (fun b => D (X b) (T b)) = (fun b => if b then D y u else D x t) := by
    funext b
    cases b <;> rfl
  unfold D at heq
  rw [heq] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public
