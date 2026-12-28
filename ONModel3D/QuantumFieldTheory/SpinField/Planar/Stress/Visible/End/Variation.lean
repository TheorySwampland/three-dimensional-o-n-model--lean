module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Rotation

/-! The ambient angular velocity multiplied by a scalar cutoff.
At any point where the cutoff is constant, the derivative is skew
and its action on a scalar window is the angular variation. -/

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

def angularRow (i j k : Fin 3) : Point 2 →L[ℝ] ℝ :=
  (coord k).comp (Stress.Collision.turn i j).mulVecLin.toContinuousLinearMap

def angularField (i j : Fin 3) (g : RealTest) (k : Fin 3) : RealTest :=
  SchwartzMap.smulLeftCLM ℝ (angularRow i j k) g

theorem angularField_apply (i j : Fin 3) (g : RealTest) (x : Point 2) :
    (fun k => angularField i j g k x) = g x • (Stress.Collision.turn i j).mulVec x := by
  funext k
  rw [angularField, SchwartzMap.smulLeftCLM_apply_apply (angularRow i j k).hasTemperateGrowth]
  change (Stress.Collision.turn i j).mulVec x k * g x =
    g x * (Stress.Collision.turn i j).mulVec x k
  exact mul_comm _ _

theorem angularField_trace (i j : Fin 3) {x : Point 2} {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, g y = c) :
    (strain (angularField i j g) x).trace = 0 := by
  rw [trace_strain, wardDivergence, sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have he : ⇑(angularField i j g k) =ᶠ[𝓝 x] ⇑(c • angularRow i j k) := by
    filter_upwards [hc] with y hy
    exact (congrFun (angularField_apply i j g y) k).trans
      (by rw [hy]; rfl)
  rw [wardPartial_apply, he.fderiv_eq, ContinuousLinearMap.fderiv]
  change c * (Stress.Collision.turn i j).mulVec (Pi.single k 1) k = 0
  have hz : (Stress.Collision.turn i j) k k = 0 := by
    have h := congrFun (congrFun (Stress.Collision.turn_skew i j) k) k
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  rw [Matrix.mulVec_single_one]
  change c * Stress.Collision.turn i j k k = 0
  rw [hz, mul_zero]

theorem angularField_divergence (i j : Fin 3) {x : Point 2} {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, g y = c) :
    divergence (angularField i j g) x = 0 := by
  rw [← StressTensor.Ward.trace_strain, Geometry.Probe.strain_eq]
  exact angularField_trace i j hc

theorem angularField_test (i j : Fin 3) (Δ : ℝ) (f : RealTest) {c : ℝ}
    (hc : ∀ x ∈ tsupport ⇑f, ∀ᶠ y in 𝓝 x, g y = c) :
    scalarWard Δ (angularField i j g) f = c • angleTest i j f := by
  apply SchwartzMap.ext
  intro x
  rw [scalarWard_apply, smul_apply, angleTest_apply]
  by_cases hx : x ∈ tsupport ⇑f
  · rw [angularField_trace i j (hc x hx), angularField_apply, (hc x hx).self_of_nhds,
      Stress.Collision.turn, Matrix.sub_mulVec, Matrix.single_mulVec_eq, Matrix.single_mulVec_eq,
      one_mul, one_mul, map_smul, map_sub, map_sub]
    simp only [axis, smul_eq_mul]
    ring
  rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  simp

namespace Block

def replace (a : Block) (k : Fin a.n) (f : RealTest) : Block :=
  ⟨a.n, a.l, Function.update a.f k f⟩

theorem colors (a : Block) : colorTest a.l a.tests = a.f := by
  funext k
  apply SchwartzMap.ext
  intro z
  change Geometry.Probe.spin (a.l k) (a.f k) z (a.l k) = _
  rw [spin_component, ite_eq_left rfl]

theorem action_moment {S : Set (Point 2)} (ha : a.InRegion S)
    (hm : RepresentsCompactMoments μ K) (hk : MagneticSmooth K)
    (Δ : ℝ) (v : Fin 3 → RealTest) :
    (∫ y, a.weight y * action Δ v (K a.n a.l) y) =
      ∑ k, mixedMoment μ (a.replace k (scalarWard Δ v (a.f k))).tests := by
  have hd : Pairwise fun i j => Disjoint (tsupport ⇑(a.tests i)) (tsupport ⇑(a.tests j)) :=
    fun i j hij => (ha.separate hij).mono (component_support _ _) (component_support _ _)
  have h := (color_integral hm hk a.l (Block.tests_compact ha.compact) hd Δ v).2
  simp_rw [variation_color, colors] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h
  exact mul_comm _ _

theorem replace_zero (a : Block) (k : Fin a.n) (μ : FieldLaw 2) :
    mixedMoment μ (a.replace k 0).tests = 0 := by
  have he : (a.replace k 0).tests k = 0 := by
    apply SchwartzMap.ext
    intro z
    change Function.update a.f k 0 k z • EuclideanSpace.single (a.l k) (1:ℝ) = _
    rw [Function.update_self, zero_apply, zero_smul]
    rfl
  refine integral_eq_zero_of_ae (Eventually.of_forall fun φ => ?_)
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [he, map_zero])

theorem replace_join (a b : Block) (k : Fin a.n) (f : RealTest) :
    (a.join b).replace (Fin.castAdd b.n k) f = (a.replace k f).join b := by
  have he : Function.update (Fin.append a.f b.f) (Fin.castAdd b.n k) f =
      Fin.append (Function.update a.f k f) b.f := by
    funext i
    cases i using Fin.addCases with
    | left i =>
      by_cases h : i = k
      · subst i
        simp only [Function.update_self, Fin.append_left]
      · simp only [Function.update_of_ne h, Function.update_of_ne (Fin.castAdd_inj.not.mpr h),
          Fin.append_left]
    | right i =>
      have hn : Fin.natAdd a.n i ≠ Fin.castAdd b.n k := by
        intro h
        have hi := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hi
        omega
      rw [Function.update_of_ne hn, Fin.append_right, Fin.append_right]
  exact congrArg (fun h => Block.mk (a.n+b.n) (Fin.append a.l b.l) h) he

theorem action_join {S : Set (Point 2)} (hab : (a.join b).InRegion S)
    (hm : RepresentsCompactMoments μ K) (hk : MagneticSmooth K)
    (Δ : ℝ) (i j : Fin 3) (g : RealTest)
    (ha : ∀ k, ∀ x ∈ tsupport ⇑(a.f k), ∀ᶠ z in 𝓝 x, g z = 1)
    (hb : ∀ k, ∀ x ∈ tsupport ⇑(b.f k), ∀ᶠ z in 𝓝 x, g z = 0) :
    (∫ y, (a.join b).weight y *
      action Δ (angularField i j g) (K (a.n+b.n) (Fin.append a.l b.l)) y) =
      ∑ k, mixedMoment μ ((a.angle i j k).join b).tests := by
  refine (action_moment hab hm hk Δ (angularField i j g)).trans ?_
  let F := fun k : Fin (a.n+b.n) => mixedMoment μ
    ((a.join b).replace k (scalarWard Δ (angularField i j g) ((a.join b).f k))).tests
  refine (Fin.sum_univ_add (a := a.n) (b := b.n) F).trans ?_
  have hz (k : Fin b.n) : scalarWard Δ (angularField i j g)
      ((a.join b).f (Fin.natAdd a.n k)) = 0 := by
    simp only [join, Fin.append_right, angularField_test i j Δ _ (hb k), zero_smul]
  have hzero (k : Fin b.n) : F (Fin.natAdd a.n k) = 0 := by
    unfold F
    erw [hz k]
    exact replace_zero _ _ _
  simp only [hzero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : scalarWard Δ (angularField i j g) ((a.join b).f (Fin.castAdd b.n k)) =
      angleTest i j (a.f k) := by
    simp only [join, Fin.append_left, angularField_test i j Δ _ (ha k), one_smul]
  unfold F
  erw [he, replace_join]
  rfl

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
