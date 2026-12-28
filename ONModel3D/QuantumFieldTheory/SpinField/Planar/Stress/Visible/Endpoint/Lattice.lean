module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# A uniformly bounded representative for a separated magnetic word

The representative and the lattice word have the same pairing with
every exterior measurement in the original Gibbs law. The representative
has a pointwise bound, so its absolute first moment is controlled in
every free graph, including both graphs obtained by cutting an annulus.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

open StatisticalMechanics SmallWindow
open Thermal.Dose (arm)

variable {m : ℕ} {x : Config 2 m} {A B : ℝ} {P Q : Set Site} {F G X Y : Observable}

/-- The word in its own mesh units. -/
def raw (z : Spacing → Spacing) (p : ℕ+) (l : Fin m → Fin 2) (x : Config 2 m) : Observable :=
  fun σ => (z (inverseWidth p)).val ^ m * ∏ i, (σ (centers p x i)).val (l i)

structure Represents (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : Set Site)
    (F X : Observable) (A : ℝ) : Prop where
  continuous : Continuous F
  support : DependsOn F P
  bound : ∀ σ, |F σ| ≤ A
  original : IsBoundedObservable X
  localize : DependsOn X P
  equal : ∀ Y, IsBoundedObservable Y → DependsOn Y Pᶜ →
    (∫ σ, F σ * Y σ ∂ν.toMeasure) = ∫ σ, X σ * Y σ ∂ν.toMeasure

theorem Represents.pair (hf : Represents ν P F X A) (hg : Represents ν Q G Y B)
    (hd : Disjoint P Q) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) = ∫ σ, X σ * Y σ ∂ν.toMeasure := by
  rw [hf.equal G (.of_continuous hg.continuous)
    (hg.support.mono fun _ hq hp => Set.disjoint_left.mp hd hp hq)]
  simp_rw [mul_comm (X _)]
  exact hg.equal X hf.original (hf.localize.mono fun _ hp hq => Set.disjoint_left.mp hd hp hq)

private theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    {t : ℝ} (hp : 0 < t) (hu : t ≤ 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in atTop,
      (z (inverseWidth p)).val * arm betaChi (box (steps t p - 1)) 0 ≤ L := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  obtain ⟨L, hL, hl⟩ := arm_scale_bound hν hS h hC (eventually_atTop.2 ⟨2, hc⟩) (p := 2)
    (by linarith only [h.upper]) (by norm_num)
  refine ⟨Real.sqrt (L * (t / 2) ^ (-(2 : ℝ))), by positivity, ?_⟩
  filter_upwards [tendsto_inverseWidth.eventually hl, steps_pos hp,
    (steps_limit hp).eventually_const_le (half_lt_self hp)] with p hstep hr hs
  have he := hstep (steps t p) (by rw [max_eq_left hr]; exact (steps_upper hp p).trans hu)
  rw [max_eq_left hr, armCost, ite_eq_right hr.ne'] at he
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (half_pos hp) hs (by norm_num)) hL.le)

theorem Layout.representative (hν : IsFreeBoundaryState betaChi ν)
    {p : ℕ+} {r : ℕ} (hg : Layout (centers p x) r P)
    (l : Fin m → Fin 2) {L : ℝ}
    (hl : (z (inverseWidth p)).val * arm betaChi (box (r-1)) 0 ≤ L) :
    ∃ F, Represents ν P F (raw z p l x) (L ^ m) := by
  let u := centers p x
  let w := (z (inverseWidth p)).val
  have hw : 0 < w := (z (inverseWidth p)).property
  refine ⟨fun σ => w ^ m * ∏ i, face r (u i) (l i) σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
      face_continuous r (u i) (l i))
  · intro σ τ he
    exact congrArg (w ^ m * ·) (Finset.prod_congr rfl fun i _ =>
      (face_depends hg.pos (u i) (l i)).mono (hg.support i) he)
  · intro σ
    have hf (i) : |w * face r (u i) (l i) σ| ≤ L := by
      rw [abs_mul, abs_of_pos hw]
      exact (mul_le_mul_of_nonneg_left (face_bound _ _ _ _) hw.le).trans hl
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => abs_nonneg (w * face r (u i) (l i) σ)) (fun i _ => hf i)
    simpa only [← Finset.abs_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using hprod
  · exact .of_continuous (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (EuclideanSpace.proj (l i)).continuous.comp (continuous_apply (u i)).subtypeVal))
  · intro σ τ he
    exact congrArg (w ^ m * ·) (Finset.prod_congr rfl fun i _ =>
      congrArg (fun a : Spin 2 => a.val (l i)) (he _ (hg.support i (Shell.Arm.center _ _))))
  · intro Y hY hy
    simp only [raw, mul_assoc, integral_const_mul]
    exact congrArg (w ^ m * ·) (replace hν hg.pos hg.separate hg.support l hY hy)

theorem representatives (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (l : Fin m → Fin 2) (hx : Function.Injective x)
    {U : Set (Point 2)} (ho : IsOpen U) (hu : ∀ i, x i ∈ U)
    (T : ℕ+ → Set Site) (hT : ∀ p, position (inverseWidth p) ⁻¹' U ⊆ T p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in atTop, ∃ F, Represents ν (T p) F (raw z p l x) A := by
  obtain ⟨t, hpos, hle, hgeo⟩ := exists_layout hx ho hu
  obtain ⟨L, hL, hl⟩ := arm_bound hν hS h ht hpos hle
  refine ⟨L ^ m, pow_pos hL _, ?_⟩
  filter_upwards [hgeo, hl] with p hg hp
  have hg' : Layout (centers p x) (steps t p) (T p) :=
    ⟨hg.pos, hg.separate, fun i => (hg.support i).trans (hT p)⟩
  exact hg'.representative hν l hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint
end
