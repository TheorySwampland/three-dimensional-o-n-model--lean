module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal

/-! Resolve a moved thermal window product into normalized lattice entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Stress (position)
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common.Stokes (pairing probe kernel windowBox grid factor)

open Selection.Observation.Estimate.Discrete.Common.Stokes (probe_eq kernel_mass)

variable {m n : ℕ} {X : Observable} {h : ℝ}

def move (a : Site) (X : Observable) : Observable := QFTInfra.LatticeMaximalCorrelation.shift a X

theorem continuous_move (hX : Continuous X) (a : Site) : Continuous (move a X) :=
  hX.comp (continuous_pi fun _ => continuous_apply _)

theorem entry_move (b : Length.Band) (z : Spacing) (X : Observable)
    (l : Fin m → Fin 2) (x : Fin m → Site) (a : Site) :
    entry b z (move a X) l x = entry b z X l (fun i => x i - a) := by
  have he := (Detect.Posterior.shift_preserving (Detect.Row.of_band b) a).integral_comp'
    (fun σ => X σ * ∏ i, (σ (x i - a)).val (l i))
  have hv (i : Fin m) (σ : SpinConfiguration 2) : Posterior.shift a σ (x i - a) = σ (x i) :=
    congrArg σ (show a + (x i - a) = x i by abel)
  simp only [hv] at he
  exact congrArg (z.val^m * ·) he

def coefficient (n : ℕ) (h : ℝ) (v : Fin m → Site) : ℝ :=
  ∏ i, Selection.Observation.Estimate.Discrete.Common.Stokes.kernel n h (v i)

theorem coefficient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → 1 ≤ (n:ℝ)*h →
      ∀ m : ℕ, ∑ v ∈ grid m n h, |coefficient n h v| ≤ C^m := by
  obtain ⟨C,hC,hb⟩ := kernel_mass
  refine ⟨C,hC,fun n hn h hh hℓ m => ?_⟩
  simp only [coefficient,Finset.abs_prod,grid,
    ← Finset.prod_univ_sum (fun _ : Fin m => windowBox n h)
      (fun _ w => |Selection.Observation.Estimate.Discrete.Common.Stokes.kernel n h w|),Fin.prod_const]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hb n hn h hh hℓ) m

theorem pairing_eq (b : Length.Band) (z : Spacing) (hX : Continuous X)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) (l : Fin m → Fin 2)
    (x : Fin m → Site) (a : Site) :
    pairing (XY.freeState b) X a (probe (fun _ => z) n h l x) =
      ∑ v ∈ grid m n h, coefficient n h v * entry b z X l (fun i => (x+v) i - a) := by
  have he (σ) :
      move a X σ * probe (fun _ => z) n h l x σ =
      ∑ v ∈ grid m n h, Selection.Observation.Estimate.Discrete.Common.Stokes.factor (fun _ => z) n h v *
        (move a X σ * ∏ i, (σ ((x+v) i)).val (l i)) := by
    rw [probe_eq _ hn hh hℓ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  change (∫ σ, move a X σ * probe (fun _ => z) n h l x σ ∂(XY.freeState b).toMeasure) = _
  simp_rw [he]
  have hi (v : Fin m → Site) :
      Integrable (fun σ => move a X σ * ∏ i, (σ ((x+v) i)).val (l i))
        (XY.freeState b).toMeasure :=
    ((continuous_move hX a).mul (Read.word_continuous l (x+v))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum _ fun v _ => (hi v).const_mul _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_const_mul,← entry_move b z X l (x+v) a,entry]
  simp only [Selection.Observation.Estimate.Discrete.Common.Stokes.factor,Finset.prod_mul_distrib,Fin.prod_const,coefficient,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
