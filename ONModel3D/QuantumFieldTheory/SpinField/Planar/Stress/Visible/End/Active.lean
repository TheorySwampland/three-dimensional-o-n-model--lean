module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Result

/-! The active torque identity for finite magnetic representatives.
The far tests lie outside the cutoff. On each inner test the magnetic
action is precisely the derivative of the pushed-forward window. -/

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

namespace Table

variable [Fintype ι] [Fintype κ]

theorem angle_moment (hw : WardMoments μ) (A : Table ι) (B : Table κ) (i j : Fin 3) :
    (∑ k : ι × κ, A.coeff k.1 * B.coeff k.2 * ∑ t,
      mixedMoment μ (((A.term k.1).angle i j t).join (B.term k.2)).tests) =
      ∫ φ, (A.angle i j).value φ * B.value φ ∂μ.toMeasure := by
  simp_rw [← value_join]
  rw [expectation hw]
  simp only [angle, join, Fintype.sum_prod_type, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (t : κ) (k : Fin (A.term s).n) => A.coeff s * B.coeff t *
      mixedMoment μ (((A.term s).angle i j k).join (B.term t)).tests)

private theorem action_sources (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (g : RealTest)
    (hne : ∀ x, radius x < 1/8 → g x = 1) (hfa : ∀ x, 1/4 < radius x → g x = 0)
    (i j : Fin 3) :
    (∑ k, (sources Δ r A B).coeff k * ∫ y, ((sources Δ r A B).term k).weight y *
      action Δ (angularField i j g)
        (K ((sources Δ r A B).term k).n ((sources Δ r A B).term k).l) y) =
      ∫ φ, ((A.approx Δ r 0).angle i j).value φ *
        ((B.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure := by
  have hk : MagneticSmooth K := by
    intro n l Y hy
    rw [← magneticExtension_spin K n l]
    exact (hl.conformal.smooth _ _).contDiffAt
      ((Fixed.Construction.isOpen_injective_config n).mem_nhds hy)
  refine Eq.trans ?_ (angle_moment hl.moments (A.approx Δ r 0)
    ((B.approx Δ r 0).invert Δ) i j)
  refine Finset.sum_congr rfl fun k _ => ?_
  let a := (A.approx Δ r 0).term k.1
  let b := ((B.approx Δ r 0).invert Δ).term k.2
  have h₁ (t : Fin a.n) (z : Point 2) (hz : z ∈ tsupport ⇑(a.f t)) :
      ∀ᶠ u in 𝓝 z, g u = 1 := by
    have ht := ((ha.punctured Δ r 0 k.1).subset t hz).2
    rw [sub_zero] at ht
    exact ((Geometry.continuous_radius.tendsto z).eventually_lt_const
      (by linarith : radius z < 1/8)).mono hne
  have h₂ (t : Fin b.n) (z : Point 2) (hz : z ∈ tsupport ⇑(b.f t)) :
      ∀ᶠ u in 𝓝 z, g u = 0 := by
    have ht : 1 < radius z := (hb.infinity Δ (small_le hr) k.2).subset t hz
    exact ((Geometry.continuous_radius.tendsto z).eventually_const_lt
      (by linarith : 1/4 < radius z)).mono hfa
  exact congrArg ((sources Δ r A B).coeff k * ·)
    (Block.action_join (a := a) (b := b) (sources_region ha hb Δ hr k)
      hl.represents hk Δ i j g h₁ h₂)

theorem stress_finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : LocalLaw (Shear.Single.ordered K Δ B₀) K Δ)
    (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hcut : ∀ k, tsupport ⇑(wardPartial ℝ k g) ⊆ ringRegion)
    (hne : ∀ x, radius x < 1/8 → g x = 1) (hfa : ∀ x, 1/4 < radius x → g x = 0)
    (i j : Fin 3) :
    (∫ x, ∑ s, ∑ t, finite (magneticExtension K) Δ r (stressEntry K Δ B₀ s t) A B x 0 *
      (turn i j).mulVec x t * wardPartial ℝ s g x) =
      ∫ φ, ((A.approx Δ r 0).angle i j).value φ *
        ((B.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure := by
  let α := fun k : Fin 3 × Fin 3 => fun x =>
    (turn i j).mulVec x k.2 * wardPartial ℝ k.1 g x
  let V := fun k : Fin 3 × Fin 3 => stressEntry K Δ B₀ k.1 k.2
  have hα (k : Fin 3 × Fin 3) : Continuous (α k) :=
    ((continuous_apply k.2).comp (continuous_const.matrix_mulVec continuous_id)).mul
      (wardPartial ℝ k.1 g).continuous
  have hs (k : Fin 3 × Fin 3) : tsupport (α k) ⊆ ringRegion :=
    (tsupport_mul_subset_right (f := fun x => (turn i j).mulVec x k.2)
      (g := ⇑(wardPartial ℝ k.1 g))).trans (hcut k.1)
  have hw := magneticLaw hν hS h
  refine Eq.trans ?_ ((integral_sum_finite hw ha hb hr α V hα hs).trans
    (Eq.trans ?_ (action_sources hw ha hb hr g hne hfa i j)))
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Fintype.sum_prod_type, α, V]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  · refine Finset.sum_congr rfl fun k _ => congrArg ((sources Δ r A B).coeff k * ·) ?_
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    have ho := sources_onRing ha hb Δ hr k
    by_cases hy : y ∈ ((sources Δ r A B).term k).region
    · exact congrArg (((sources Δ r A B).term k).weight y * ·)
        (ho.rotation hν hS h hl hy g hg hcut i j)
    have he : ((sources Δ r A B).term k).weight y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (Block.support_weight ho.compact h))
    rw [he, zero_mul, zero_mul]

theorem stress_finite_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hl : LocalLaw (Shear.Single.ordered K Δ B₀) K Δ)
    {p : ℝ} (hp : 3 < p) {u v : Space (magneticExtension K) Δ}
    (ha : A.Represents (magneticExtension K) Δ p u)
    (hb : B.Represents (magneticExtension K) Δ p v)
    (g : RealTest) (hg : HasCompactSupport ⇑g)
    (hcut : ∀ k, tsupport ⇑(wardPartial ℝ k g) ⊆ ringRegion)
    (hne : ∀ x, radius x < 1/8 → g x = 1) (hfa : ∀ x, 1/4 < radius x → g x = 0)
    (hij : i ≠ j) :
    Tendsto (fun r => ∫ x, ∑ s, ∑ t,
      finite (magneticExtension K) Δ r (stressEntry K Δ B₀ s t) A B x 0 *
      (turn i j).mulVec x t * wardPartial ℝ s g x) atBot
      (𝓝 ⟪v,Insertion.Radial.angularVelocity (magneticExtension K) Δ i j u⟫_ℝ) := by
  refine (angle_pair_limit (magneticLaw hν hS h) hp ha hb hij).congr' ?_
  filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
  exact (stress_finite (r := r) hν hS h hl ha.valid hb.valid hr g hg hcut hne hfa i j).symm

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
