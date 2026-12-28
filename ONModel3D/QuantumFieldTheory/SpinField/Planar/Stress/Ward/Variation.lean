module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
public import StressTensor.IsingIII.WardCharge.Parts

/-! Integration by parts in the magnetic positions. The compact product calculation
of Ising III, WardCharge/Variation and WardCharge/Parts, applies to each real color
assignment separately. The resulting sum is the vector-valued XY response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped ContDiff Topology

namespace WardFlux

open Critical.Interaction
open UniqueCFT (wardProduct contDiff_wardProduct hasCompactSupport_wardProduct tsupport_wardProduct)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (divergence)
open StressTensor.IsingIII.WardCharge (action motion motion_eq_sum flux flux_smooth flux_support
  product_variation)
open Fixed.Construction.Response (transpose_integrable integrable_weight)

local notation "scalarWard" => QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.wardTest
local notation "axisSlot" => StressTensor.IsingIII.WardCharge.direction

variable {n : ℕ} {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

/-- Smoothness of each fixed color assignment on distinct configurations. -/
def MagneticSmooth (K : Kernel 2) : Prop :=
  ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ContDiffAt ℝ ∞ (K n l) y

theorem project_ward (Δ : ℝ) (v : Fin 3 → RealTest) (f : SpinTest 2) (i : Fin 2) :
    projectTest (N := 2) i (wardTest Δ v f) = scalarWard Δ v (projectTest (N := 2) i f) := by
  apply SchwartzMap.ext
  intro x
  let p : SpinSpace 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd : fderiv ℝ ⇑(projectTest (N := 2) i f) x =
      p.comp (fderiv ℝ f x) := by
    change fderiv ℝ (⇑p ∘ ⇑f) x = _
    exact (p.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  rw [Geometry.Probe.scalarWard_apply, hd]
  change (wardTest Δ v f x) i = _
  rw [wardTest_apply]
  rfl

/-- Scalar variation in one magnetic slot after transferring derivatives off the tests. -/
def magneticSlot (Δ : ℝ) (v : Fin 3 → RealTest) (S : Config 2 n → ℝ)
    (f : Fin n → RealTest) (i : Fin n) (y : Config 2 n) : ℝ :=
  (∑ j, fderiv ℝ S y (axisSlot i j) * flux v f i j y) +
    S y * (Δ / 3 * divergence v (y i) * wardProduct f y)

private theorem slot_transpose (S : Config 2 n → ℝ) {f : Fin n → RealTest}
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hs : ∀ y ∈ tsupport (wardProduct f), ContDiffAt ℝ ∞ S y)
    (Δ : ℝ) (v : Fin 3 → RealTest) (i : Fin n) :
    Integrable (magneticSlot Δ v S f i) ∧
      (∫ y, magneticSlot Δ v S f i y) =
        ∫ y, S y * wardProduct (Function.update f i (scalarWard Δ v (f i))) y := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hc := hasCompactSupport_wardProduct hf
  have hF (j : Fin 3) := transpose_integrable (axisSlot i j) (flux_smooth v f i j)
    (show HasCompactSupport (flux v f i j) from hc.mul_left)
    (fun y hy => hs y (flux_support v f i j hy))
  have hG : Integrable (fun y => S y * (Δ / 3 * divergence v (y i) * wardProduct f y)) :=
    integrable_weight
      ((continuous_const.mul ((divergence v).continuous.comp (continuous_apply i))).mul
        (contDiff_wardProduct f).continuous) hc.mul_left fun y hy =>
      (hs y (tsupport_mul_subset_right hy)).continuousAt
  have h₁ := integrable_finsetSum Finset.univ fun j _ => (hF j).1
  have h₂ := integrable_finsetSum Finset.univ fun j _ => (hF j).2.1
  refine ⟨h₂.add hG, ?_⟩
  simp only [magneticSlot, product_variation, mul_add, mul_neg, Finset.mul_sum]
  rw [integral_add h₂ hG, integral_add
    (f := fun y => -(∑ j, S y * fderiv ℝ (flux v f i j) y (axisSlot i j))) h₁.neg hG,
    integral_neg, integral_finsetSum _ (fun j _ => (hF j).1),
    integral_finsetSum _ (fun j _ => (hF j).2.1)]
  simp_rw [fun j => (hF j).2.2, Finset.sum_neg_distrib, neg_neg]

private theorem slot_sum (Δ : ℝ) (v : Fin 3 → RealTest) (S : Config 2 n → ℝ)
    (f : Fin n → RealTest) (y : Config 2 n) :
    action Δ v S y * wardProduct f y = ∑ i, magneticSlot Δ v S f i y := by
  rw [action, motion_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul, add_mul, Finset.sum_mul, Finset.mul_sum,
    magneticSlot, flux, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Magnetic product tests in a fixed assignment of the two spin colors. -/
def colorTest (l : Fin n → Fin 2) (f : Fin n → SpinTest 2) (i : Fin n) : RealTest :=
  projectTest (N := 2) (l i) (f i)

theorem compact_color (l : Fin n → Fin 2) {f : Fin n → SpinTest 2}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (i : Fin n) :
    HasCompactSupport ⇑(colorTest l f i) :=
  hasCompactSupport_projectTest (hf i) _

theorem variation_color (l : Fin n → Fin 2) (f : Fin n → SpinTest 2)
    (Δ : ℝ) (v : Fin 3 → RealTest) (i : Fin n) :
    colorTest l (Function.update f i (wardTest Δ v (f i))) =
      Function.update (colorTest l f) i (scalarWard Δ v (colorTest l f i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [colorTest, Function.update_self]
    exact project_ward Δ v (f i) (l i)
  · simp only [colorTest, Function.update_of_ne hj]

def magneticSupport (f : Fin n → SpinTest 2) : Set (Config 2 n) :=
  {y | ∀ i, y i ∈ tsupport ⇑(f i)}

theorem magneticSupport_compact {f : Fin n → SpinTest 2} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    IsCompact (magneticSupport f) := isCompact_pi_infinite hf

theorem magneticSupport_injective {f : Fin n → SpinTest 2}
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (y : Config 2 n) (hy : y ∈ magneticSupport f) : Function.Injective y := by
  intro i j hij
  by_contra h
  exact Set.disjoint_left.mp (hd h) (hy i) (hij.symm ▸ hy j)

theorem color_support (l : Fin n → Fin 2) (f : Fin n → SpinTest 2) :
    tsupport (wardProduct (colorTest l f)) ⊆ magneticSupport f :=
  fun _ hy i => tsupport_projectTest_subset (N := 2) (l i) (f i)
    (tsupport_wardProduct _ hy i)

theorem color_integral (hk : RepresentsCompactMoments μ K) (hs : MagneticSmooth K)
    (l : Fin n → Fin 2) {f : Fin n → SpinTest 2}
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (Δ : ℝ) (v : Fin 3 → RealTest) :
    Integrable (fun y => action Δ v (K n l) y * wardProduct (colorTest l f) y) ∧
      (∫ y, action Δ v (K n l) y * wardProduct (colorTest l f) y) =
        ∑ i, mixedMoment μ (fun j => componentTest (l j)
          (colorTest l (Function.update f i (wardTest Δ v (f i))) j)) := by
  have h := slot_transpose (K n l) (compact_color l hf)
    (fun y hy => hs n l y (magneticSupport_injective hd y (color_support l f hy))) Δ v
  simp_rw [slot_sum]
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).2, ← variation_color]
  exact (hk n l _ (compact_color l
    (compact_tests_update hf i (wardTest_compact Δ v (hf i))))).2.symm

/-- The identity at every magnetic point is integrated over the magnetic windows
only after all derivatives have been transferred to the kernel. -/
theorem integral_action (hm : WardMoments μ) (hk : RepresentsCompactMoments μ K)
    (hs : MagneticSmooth K) {f : Fin n → SpinTest 2}
    (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hd : Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j)))
    (Δ : ℝ) (v : Fin 3 → RealTest) :
    (∑ l : Fin n → Fin 2, ∫ y, action Δ v (K n l) y * wardProduct (colorTest l f) y) =
      wardResponse μ Δ v f := by
  simp_rw [fun l => (color_integral hk hs l hf hd Δ v).2]
  rw [Finset.sum_comm, wardResponse]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (OrderedPhase.Flat.mixedMoment_component
    (N := 2) (μ := μ) (fun _ _ => hm _ _) _).symm

theorem action_continuousAt (hs : MagneticSmooth K) (l : Fin n → Fin 2)
    (Δ : ℝ) (v : Fin 3 → RealTest) {y : Config 2 n} (hy : Function.Injective y) :
    ContinuousAt (action Δ v (K n l)) y := by
  have h := hs _ l y hy
  have hv : Continuous (motion (m := n) v) :=
    continuous_pi fun i => continuous_pi fun j => (v j).continuous.comp (continuous_apply i)
  have hd : Continuous (fun z : Config 2 n => ∑ i, divergence v (z i)) :=
    continuous_finsetSum _ fun i _ => (divergence v).continuous.comp (continuous_apply i)
  exact ((h.continuousAt_fderiv (by simp)).clm_apply hv.continuousAt).add
    ((continuousAt_const.mul hd.continuousAt).mul h.continuousAt)

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
