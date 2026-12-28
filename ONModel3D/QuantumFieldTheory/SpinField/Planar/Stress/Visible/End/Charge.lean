module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Stationary

/-! Apply the one-stress local Ward law at separated magnetic
points. The skew velocity field has zero divergence, so the full
cutoff action is just the sum of the magnetic slot derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space)
open WardFlux (MagneticSmooth colorTest color_integral variation_color)
open StressTensor.IsingIII.WardCharge (action motion)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (divergence)
open Stress.Geometry.Probe (scalarWard_apply component_support spin_component)
local notation "scalarWard" => QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.wardTest

variable {ι κ : Type} {K : Kernel 2} {μ : FieldLaw 2} {Δ : ℝ} {r : Spacing}
    {g : RealTest} {a b : Block} {A : Table ι} {B : Table κ} {i j : Fin 3}

open NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (magnify)
open WardFlux.Single (localAction LocalLaw Killing localCharge current)
open WardFlux (jac entry)
open Stress.Collision (turn turn_skew)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {n : ℕ} {x : Point 2} {y : Config 2 n} {q B₀ : ℝ}

theorem jac_mulVec (R : Tensor) (x : Point 2) (a b : Fin 3) : jac R.mulVec x a b = R a b := by
  let L := (coord a).comp R.mulVecLin.toContinuousLinearMap
  change fderiv ℝ L x (axis b) = _
  rw [L.fderiv]
  change R.mulVec (Pi.single b 1) a = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem killing_mulVec {R : Tensor} (hR : R.transpose = -R) : Killing R.mulVec := by
  intro x
  refine ⟨0, fun a b => ?_⟩
  have he : R b a = - R a b := congrFun (congrFun hR a) b
  simp only [jac_mulVec, he, add_neg_cancel, ite_self]

private theorem local_rotation (i j : Fin 3) (Δ : ℝ) (U : Config 2 n → ℝ)
    (y : Config 2 n) (k : Fin n) :
    localAction Δ U y (turn i j).mulVec k =
      fderiv ℝ U y (Pi.single k ((turn i j).mulVec (y k))) := by
  have hz (a : Fin 3) : jac (turn i j).mulVec (y k) a a = 0 := by
    rw [jac_mulVec]
    have ht := congrFun (congrFun (turn_skew i j) a) a
    rw [Matrix.transpose_apply, Matrix.neg_apply] at ht
    linarith
  simp only [localAction, hz, Finset.sum_const_zero, mul_zero, zero_mul, add_zero]

private theorem motion_rotation (i j : Fin 3) (g : RealTest) (y : Config 2 n) :
    motion (angularField i j g) y =
      ∑ k, g (y k) • Pi.single k ((turn i j).mulVec (y k)) := by
  funext a
  rw [Finset.sum_apply]
  change (fun b => angularField i j g b (y a)) = _
  rw [angularField_apply]
  simp [Pi.smul_apply, Pi.single_apply, smul_ite]

theorem rotation_action (Δ : ℝ) (U : Config 2 n → ℝ) (i j : Fin 3)
    (hc : ∀ k, ∀ᶠ z in 𝓝 (y k), g z = g (y k)) :
    (∑ k, g (y k) * localAction Δ U y (turn i j).mulVec k) =
      action Δ (angularField i j g) U y := by
  have hd (k : Fin n) : divergence (angularField i j g) (y k) = 0 :=
    angularField_divergence i j (hc k)
  rw [action, motion_rotation, map_sum]
  simp only [local_rotation, map_smul, smul_eq_mul, hd, Finset.sum_const_zero,
    mul_zero, zero_mul, add_zero]

theorem Block.OnRing.rotation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : LocalLaw (Shear.Single.ordered K Δ B₀) K Δ)
    (ha : a.OnRing) {Y : Config 2 a.n} (hy : Y ∈ a.region)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hcut : ∀ k, tsupport ⇑(wardPartial ℝ k g) ⊆ Table.ringRegion) (i j : Fin 3) :
    (∫ x, ∑ k : Fin 3 × Fin 3, ((turn i j).mulVec x k.2 * wardPartial ℝ k.1 g x) *
      Expansion.measure (magneticExtension K) Δ a.l 32 x Y (stressEntry K Δ B₀ k.1 k.2)) =
      action Δ (angularField i j g) (K a.n a.l) Y := by
  have hu : ContDiff ℝ ∞ (turn i j).mulVec :=
    (turn i j).mulVecLin.toContinuousLinearMap.contDiff
  have hz (k : Fin a.n) : ∀ᶠ z in 𝓝 (Y k), g z = g (Y k) :=
    ring_stationary g hcut (ha.off hy k)
  have he := hl a.l (g := ⇑g) (c := fun k => g (Y k)) (ha.distinct Y hy)
    hu (killing_mulVec (turn_skew i j)) (g.smooth _) hg hz
  rw [← rotation_action Δ _ i j hz, ← he]
  unfold localCharge
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Fintype.sum_prod_type, current, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  change ((turn i j).mulVec x t * wardPartial ℝ s g x) * _ =
    entry (Shear.Single.ordered K Δ B₀) a.l Y s t x * (turn i j).mulVec x t * wardPartial ℝ s g x
  by_cases hg' : wardPartial ℝ s g x = 0
  · rw [hg', mul_zero, zero_mul, mul_zero]
  have hx := hcut s (subset_tsupport _ (Function.mem_support.mpr hg'))
  rw [measure_stressEntry hν hS h (by norm_num : (0:ℝ) < 32) B₀ a.l
    (ha.distinct Y hy) (ha.far Y hy x hx)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
