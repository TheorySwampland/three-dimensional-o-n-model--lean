module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Positivity

/-! Restore arbitrary bounded local spin observations under a tilt
by Cauchy on the raw prediction of the exterior weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open Recovery
open Recovery.Cell (Row atom read information)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {b : ℕ → Cut} {Y : ℕ → Ω → ℝ} {j : ℕ} {D : ℝ}

open QFTInfra.Foundation
variable {A B : ℕ → Set Site} {U : Set (Point 2)} {μ : FieldLaw 2}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick (abs_integral_mul_le_sqrt)

theorem local_bound {G X : Ω → ℝ} {W : Set Site}
    (hm : Measurable G) (hg : ∀ σ, G σ ∈ Set.Icc (0:ℝ) 1) (hX : IsBoundedObservable X)
    (hl : DependsOn X W) (hD : 0 < D)
    (hp : (∫ σ, ((ν.toMeasure[G | information W]) σ)^2 ∂ν.toMeasure) ≤ D^2) :
    (∫ σ, G σ * |X σ| ∂ν.toMeasure) ≤ D * Real.sqrt (∫ σ, X σ^2 ∂ν.toMeasure) := by
  have hG : IsBoundedObservable G :=
    ⟨hm,1,fun σ => (abs_of_nonneg (hg σ).1).trans_le (hg σ).2⟩
  have hx : Measurable[information W] (fun σ => |X σ|) :=
    Cell.measurable_local hX.abs.1 (fun _ _ h => congrArg abs (hl h))
  have hi : Integrable (G * fun σ => |X σ|) ν.toMeasure := (hG.mul hX.abs).integrable _
  rw [Relay.Label.integral_mul_condExp (Cell.information_le _) (hG.integrable ν) hx hi]
  have hu := abs_integral_mul_le_sqrt
    ((Carrier.Spin.bounded_memLp hG ν 2).condExp (m := information W) one_le_two).integrable_sq
    (Carrier.Spin.bounded_memLp hX.abs ν 2).integrable_sq
  simp only [sq_abs] at hu
  refine (le_abs_self _).trans (hu.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  exact (Real.sqrt_le_sqrt hp).trans_eq (Real.sqrt_sq hD.le)

theorem transfer {T : ℕ → Type} [∀ i, MeasurableSpace (T i)] {L : ℕ → ℕ} {n : ℕ}
    {ρ : ∀ i, Measure (T i × Ω)} {M C : ℝ} (hM : 0 ≤ M) (hD : 0 < D) (hC : M*(3*D) ≤ C)
    (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hb : Recovery.Block.Generates U μ b) (ho : Recovery.Block.Distance.One A B ν S z a b)
    (ht : Tables ν S z a μ b Y D)
    (hy : ∀ᶠ i in atTop, Measurable (Y i) ∧ (∀ σ, Y i σ ∈ Set.Icc (0:ℝ) 1) ∧
      DependsOn (Y i) (B i))
    (hr : ∀ᶠ i in atTop, (region 0 (L i) (box n) : Set Site) ⊆ A i)
    (hw : ∀ᶠ i in atTop, ∀ X : Ω → ℝ, IsBoundedObservable X →
      DependsOn X (region 0 (L i) (box n) : Set Site) →
      (∫ q, X q.2 ∂ρ i) ≤ M * ∫ σ, Y i σ * |X σ| ∂ν.toMeasure) :
    ∀ᶠ i in atTop, Energy.Density ν (ρ i) (L i) n C := by
  filter_upwards [cube hS h hb ho ht hD,hy,hr,hw] with i hi hy' hr' hw'
  intro X hx he
  have hd : DependsOn X (A i) := fun _ _ h => he (fun x hx => h x (hr' hx))
  have hp := local_bound hy'.1 hy'.2.1 hx hd (by positivity : 0 < 3*D)
    (hi hy'.1 hy'.2.1 hy'.2.2)
  refine (hw' _ hx he).trans ((mul_le_mul_of_nonneg_left hp hM).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
