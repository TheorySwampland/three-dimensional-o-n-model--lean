module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior
import Mathlib.MeasureTheory.Function.L2Space

/-! The norm of the conditional prediction on the lattice cubes
converges to the norm of the magnetic prediction on the limiting cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube

open MeasureTheory Filter Critical NonGaussian Recovery QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info)
open Recovery.Separation.Transfer (Square cost tendsto_cost)
open scoped Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2

def l2 {X : Type*} [MeasurableSpace X] (ρ : Measure X) (f : X → ℝ) : ℝ :=
  Real.sqrt (∫ x, (f x) ^ 2 ∂ρ)

theorem l2_eq_norm {X : Type*} [MeasurableSpace X] {ρ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 ρ) : l2 ρ f = ‖hf.toLp f‖ := by
  have hsq : (∫ x, (f x) ^ 2 ∂ρ) = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, pow_two]
  rw [l2, hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem l2_comp {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {ρ : Measure Ξ} {μ : Measure X} {g : Ξ → X} {f : X → ℝ}
    (hg : MeasurePreserving g ρ μ) (hf : MemLp f 2 μ) : l2 ρ (f ∘ g) = l2 μ f := by
  have hm : AEStronglyMeasurable (fun x => (f x) ^ 2) (ρ.map g) := by
    rw [hg.map_eq, show (fun x => (f x) ^ 2) = f * f from
      funext fun x => by rw [Pi.mul_apply, pow_two]]
    exact (hf.integrable_mul hf).aestronglyMeasurable
  have he := integral_map hg.measurable.aemeasurable hm
  rw [hg.map_eq] at he
  exact congrArg Real.sqrt he.symm

private theorem cost_self_zero {Ξ : Type*} [MeasurableSpace Ξ]
    (ρ : Measure Ξ) (f : Ξ → ℝ) : cost ρ f f (fun _ => 0) = ∫ ξ, (f ξ) ^ 2 ∂ρ := by
  unfold cost
  exact integral_congr_ae (.of_forall fun ξ => by
    change |0 - f ξ * f ξ| = f ξ ^ 2
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_self_nonneg _), pow_two])

private theorem square_l2 {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsFiniteMeasure ρ] {f : ℕ → Ξ → ℝ} {g : Ξ → ℝ} (h : Square ρ f g) :
    Tendsto (fun n => l2 ρ (f n)) atTop (𝓝 (l2 ρ g)) := by
  have hzero : Square ρ (fun _ _ => 0) (fun _ => 0) :=
    ⟨memLp_const _, fun _ => memLp_const _, by simp⟩
  simpa only [cost_self_zero, l2] using (tendsto_cost h h hzero).sqrt

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2} {N : ℕ → ℕ} {t : ℝ}

theorem coupled_norm_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (ht : 0 < t)
    (hr : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure)
    (hG : MeasurePreserving G ρ μ.toMeasure)
    (hfield : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    {Y : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}
    (hY : MemLp Y 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hstrong : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - Y (G ξ)) ^ 2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun i => l2 ν.toMeasure (ν.toMeasure[Z i | Cell.information (box (N i))]))
      atTop (𝓝 (l2 μ.toMeasure (μ.toMeasure[Y | info (region t)]))) := by
  let P (i : ℕ) := ν.toMeasure[Z i | Cell.information (box (N i))]
  let p := μ.toMeasure[Y | info (region t)]
  have hP (i : ℕ) : MemLp (P i) 2 ν.toMeasure := (hZ i).condExp one_le_two
  have hp : MemLp p 2 μ.toMeasure := hY.condExp one_le_two
  have hs : Square ρ (fun i => P i ∘ π i) (p ∘ G) := by
    refine ⟨hp.comp_measurePreserving hG, fun i => (hP i).comp_measurePreserving (hπ i), ?_⟩
    exact Block.Unit.Moving.single hν hS ha hl hμ (fun n => (hπ n).measurable)
      (fun n => (hπ n).map_eq) hG.measurable hG.map_eq hfield (moving ht hr) hY hZ hstrong
  have he (i : ℕ) : l2 ρ (P i ∘ π i) = l2 ν.toMeasure (P i) := l2_comp (hπ i) (hP i)
  simpa only [he, l2_comp hG hp] using square_l2 hs

theorem norm_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (ht : 0 < t)
    (hr : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    {U : Set (Point 2)} {Y : Field 2 → ℝ} (hY : Strong.Exterior.Cylinder U Y) :
    Tendsto (fun i => l2 ν.toMeasure
      (ν.toMeasure[Y ∘ field S z (a i) | Cell.information (box (N i))]))
      atTop (𝓝 (l2 μ.toMeasure (μ.toMeasure[Y | info (region t)]))) := by
  obtain ⟨ρ, hρ, π, G, hπ, hπ', hG, hG', hg⟩ := Block.Coupling.exists_coupling hS hl
  let _ : IsProbabilityMeasure ρ := hρ
  have hf (i : ℕ) : Measurable (field S z (a i)) := (lattice_scaled hS z (a i)).1
  exact coupled_norm_limit hν hS ha hl hμ ht hr (fun n => ⟨hπ n, hπ' n⟩) ⟨hG, hG'⟩ hg
    (hY.memLp _) (fun n => hY.memLp_comp _ (hf n))
    (hY.converges (fun n => (hf n).comp (hπ n)) hG hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
end
