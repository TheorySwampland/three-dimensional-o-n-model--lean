module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Negative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Weak

/-! The common tensor profile on the difference annulus. Both weak
divergences tend to zero. A passive rotation has zero limiting flux,
while the active rotation has the angular matrix element as its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space Lowest angularVelocity)
open Insertion.Radial.Mirror (WeakDivergence RigidZero)
open Stress.Visible.Spin (Family)
open Stress.Collision (turn)
open WardFlux.Single (LocalLaw)
open NonGaussian QFTInfra.Field.CorrelationFunction

namespace Table

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {μ : FieldLaw 2} {Δ p : ℝ}
    {A : Family (Table ι)} {B : Family (Table κ)} {C : Table τ}
    {U V : Family (Space (magneticExtension K) Δ)} {v : Space (magneticExtension K) Δ}
    {r : Spacing} {α : Point 2 → ℝ}

def profile (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (A : Family (Table ι))
    (B : Family (Table κ)) (v : Space G Δ) (r : Spacing)
    (i j k l : Fin 3) (x : Point 2) : ℝ :=
  slice G Δ r (A i j) (B k l) v x

theorem profile_integrable (hl : MagneticLaw μ K Δ) (ha : ∀ i j, (A i j).valid)
    (hb : ∀ i j, (B i j).valid) (hr : r.val ≤ 1/32)
    (hα : Continuous α) (hs : tsupport α ⊆ ringRegion)
    (v : Space (magneticExtension K) Δ) (i j k l : Fin 3) :
    Integrable (fun x => profile (magneticExtension K) Δ A B v r i j k l x * α x) :=
  (slice_integrable hl (ha i j) (hb k l) hr hα hs v).congr
    (.of_forall fun _ => mul_comm _ _)

theorem partial_integrable (hl : MagneticLaw μ K Δ) (ha : ∀ i j, (A i j).valid)
    (hb : ∀ i j, (B i j).valid) (hr : r.val ≤ 1/32)
    (g : RealTest) (hs : tsupport ⇑g ⊆ ringRegion)
    (v : Space (magneticExtension K) Δ) (i j k l a : Fin 3) :
    Integrable (fun x => profile (magneticExtension K) Δ A B v r i j k l x *
      wardPartial ℝ a g x) :=
  profile_integrable hl ha hb hr (wardPartial ℝ a g).continuous
    ((partial_support g a).trans hs) v i j k l

theorem left_weak (hl : MagneticLaw μ K Δ) (hp : 9 < p)
    (ha : ∀ i j, (A i j).Represents (magneticExtension K) Δ p (U i j))
    (hb : ∀ i j, (B i j).Represents (magneticExtension K) Δ p (V i j))
    (hd : C.Represents (magneticExtension K) Δ p v)
    (hU : WeakDivergence (magneticExtension K) Δ U)
    (g : RealTest) (hs : tsupport ⇑g ⊆ ringRegion) (j k l : Fin 3) :
    Tendsto (fun r => ∫ x, ∑ i, profile (magneticExtension K) Δ A B v r i j k l x *
      wardPartial ℝ i g x) atBot (𝓝 0) := by
  refine left_sum_limit hl hp (A := fun i => A i j) (V := fun i => U i j)
    (fun i => ha i j) (hb k l).valid hd (fun i => ⇑(wardPartial ℝ i g))
    (fun i => (wardPartial ℝ i g).continuous) (fun i => (partial_support g i).trans hs) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
  exact (weak_finite hl (hb k l).valid hd.valid (r := r) hr hU g hs j).symm

theorem right_weak (hl : MagneticLaw μ K Δ) (hp : 9 < p)
    (ha : ∀ i j, (A i j).Represents (magneticExtension K) Δ p (U i j))
    (hb : ∀ i j, (B i j).Represents (magneticExtension K) Δ p (V i j))
    (hd : C.Represents (magneticExtension K) Δ p v) (hv : Lowest v)
    (hV : WeakDivergence (magneticExtension K) Δ V)
    (g : RealTest) (hs : tsupport ⇑g ⊆ ringRegion) (i j l : Fin 3) :
    Tendsto (fun r => ∫ x, ∑ k, profile (magneticExtension K) Δ A B v r i j k l x *
      wardPartial ℝ k g x) atBot (𝓝 0) := by
  refine right_sum_limit hl hp (B := fun k => B k l) (V := fun k => V k l)
    (ha i j).valid (fun k => hb k l) hd hv (fun k => ⇑(wardPartial ℝ k g))
    (fun k => (wardPartial ℝ k g).continuous) (fun k => (partial_support g k).trans hs) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
  exact (weak_finite_neg hl (ha i j).valid hd.valid (r := r) hr hV g hs l).symm

private def torqueWeight (R : Tensor) (g : RealTest) (t : Fin 3 × Fin 3) (x : Point 2) : ℝ :=
  R.mulVec x t.2 * wardPartial ℝ t.1 g x

private theorem torque_continuous (R : Tensor) (g : RealTest) (t : Fin 3 × Fin 3) :
    Continuous (torqueWeight R g t) :=
  ((continuous_apply t.2).comp (continuous_const.matrix_mulVec continuous_id)).mul
    (wardPartial ℝ t.1 g).continuous

private theorem torque_support (R : Tensor) {g : RealTest}
    (hcut : ∀ a, tsupport ⇑(wardPartial ℝ a g) ⊆ ringRegion) (t : Fin 3 × Fin 3) :
    tsupport (torqueWeight R g t) ⊆ ringRegion :=
  (tsupport_mul_subset_right (f := fun x => R.mulVec x t.2)
    (g := ⇑(wardPartial ℝ t.1 g))).trans (hcut t.1)

theorem passive_limit (hl : MagneticLaw μ K Δ) (hp : 9 < p)
    (ha : ∀ i j, (A i j).Represents (magneticExtension K) Δ p (U i j))
    (hb : ∀ i j, (B i j).Represents (magneticExtension K) Δ p (V i j))
    (hd : C.Represents (magneticExtension K) Δ p v) (hv : Lowest v)
    (hV : RigidZero (magneticExtension K) Δ V)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hcut : ∀ a, tsupport ⇑(wardPartial ℝ a g) ⊆ ringRegion)
    (R : Tensor) (hR : R.transpose = -R) (i j : Fin 3) :
    Tendsto (fun r => ∫ x, ∑ k, ∑ l, profile (magneticExtension K) Δ A B v r i j k l x *
      R.mulVec x l * wardPartial ℝ k g x) atBot (𝓝 0) := by
  have ht : Tendsto (fun r => ∫ x, ∑ t : Fin 3 × Fin 3,
      finite (magneticExtension K) Δ r (V t.1 t.2) (A i j) C (-x) 0 *
        torqueWeight R g t x) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
    simpa only [Fintype.sum_prod_type, torqueWeight, Pi.zero_apply, add_zero, mul_assoc] using
      (rigid_finite_neg hl (ha i j).valid hd.valid (r := r) hr hV g hg hcut R hR 0).symm
  have h := right_sum_limit hl hp (B := fun t : Fin 3 × Fin 3 => B t.1 t.2)
    (V := fun t => V t.1 t.2) (ha i j).valid (fun t => hb t.1 t.2) hd hv
    (torqueWeight R g) (torque_continuous R g) (torque_support R hcut) ht
  simpa only [Fintype.sum_prod_type, profile, torqueWeight, mul_assoc] using h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {B₀ : ℝ} {i j : Fin 3}

theorem active_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hLocal : LocalLaw (Shear.Single.ordered K Δ B₀) K Δ) (hp : 9 < p)
    (ha : ∀ a b, (A a b).Represents (magneticExtension K) Δ p (stressEntry K Δ B₀ a b))
    (hb : ∀ a b, (B a b).Represents (magneticExtension K) Δ p (V a b))
    (hd : C.Represents (magneticExtension K) Δ p v)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hcut : ∀ a, tsupport ⇑(wardPartial ℝ a g) ⊆ ringRegion)
    (hne : ∀ x, radius x < 1/8 → g x = 1) (hfa : ∀ x, 1/4 < radius x → g x = 0)
    (hij : i ≠ j) (k l : Fin 3) :
    Tendsto (fun r => ∫ x, ∑ a, ∑ b, profile (magneticExtension K) Δ A B v r a b k l x *
      (turn i j).mulVec x b * wardPartial ℝ a g x) atBot
      (𝓝 ⟪v,angularVelocity (magneticExtension K) Δ i j (V k l)⟫_ℝ) := by
  have ht : Tendsto (fun r => ∫ x, ∑ t : Fin 3 × Fin 3,
      finite (magneticExtension K) Δ r (stressEntry K Δ B₀ t.1 t.2) (B k l) C x 0 *
        torqueWeight (turn i j) g t x) atBot
      (𝓝 ⟪v,angularVelocity (magneticExtension K) Δ i j (V k l)⟫_ℝ) := by
    simpa only [Fintype.sum_prod_type, torqueWeight, mul_assoc] using
      stress_finite_limit hν hS h hLocal (by linarith : 3 < p) (hb k l) hd g hg hcut hne hfa hij
  have he := left_sum_limit (magneticLaw hν hS h) hp
    (A := fun t : Fin 3 × Fin 3 => A t.1 t.2) (V := fun t => stressEntry K Δ B₀ t.1 t.2)
    (fun t => ha t.1 t.2) (hb k l).valid hd (torqueWeight (turn i j) g)
    (torque_continuous (turn i j) g) (torque_support (turn i j) hcut) ht
  simpa only [Fintype.sum_prod_type, profile, torqueWeight, mul_assoc] using he

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
