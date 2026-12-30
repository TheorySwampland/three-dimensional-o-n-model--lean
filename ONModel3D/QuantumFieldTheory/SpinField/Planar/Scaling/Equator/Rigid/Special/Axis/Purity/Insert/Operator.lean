module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded reading between two planes acts on the lattice plane. The bra
plane is at height zero, the reading at height a, and the ket plane at the
height a+b. The adjoint is the reflected reading with a and b exchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Stiffness.Markov (lower upper)
open Stress.Fixed (IsBoundedObservable Observable)
open Recovery.Plane (face)
open Recovery.Plane.Sheet (slab mul mul_ae slab_inner)
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe translate SlabRead bounded_memLp)
open Equator.Loop.Time.Light.Plane (Whole timeTranslate timeTranslate_ae)
open Equator.Plane.Bridge (Config)
open scoped ComplexInnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {F : Observable} (hF : IsBoundedObservable F) (a b : ℕ)

/-- A site at height n above the origin. -/
def lift (n : ℕ) : Site := Pi.single 0 (n:ℤ)

/-- A positive bound of the reading. -/
def scale {F : Observable} (hF : IsBoundedObservable F) : ℝ := max 1 hF.2.choose

theorem scale_pos : 0 < scale hF := zero_lt_one.trans_le (le_max_left _ _)

theorem le_scale (σ : Config) : |F σ| ≤ scale hF := (hF.2.choose_spec σ).trans (le_max_right _ _)

include hF in
theorem measurable_lift (n : ℕ) : Measurable fun σ : Config => F (shift (lift n) σ) :=
  hF.1.comp (continuous_shift _).measurable

theorem unit_bound (σ : Config) : |F (shift (lift a) σ) / scale hF| ≤ 1 := by
  rw [abs_div,abs_of_pos (scale_pos hF),div_le_one (scale_pos hF)]
  exact le_scale hF _

/-- The reading at height a between the planes at heights 0 and a+b. -/
def sandwich : Whole ν →L[ℂ] Whole ν :=
  (scale hF : ℂ) • slab hν (a+b) (fun σ => F (shift (lift a) σ) / scale hF)
    ((measurable_lift hF a).div_const _) (unit_bound hF a)

theorem sandwich_inner (x y : Whole ν) :
    ⟪x,sandwich hν hF a b y⟫ = ∫ σ, conj (x.val σ) *
      ((F (shift (lift a) σ) : ℂ) * y.val (shift (lift (a+b)) σ)) ∂ν.toMeasure := by
  have hc : (scale hF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos hF).ne'
  rw [sandwich,smul_apply,inner_smul_right,slab_inner,L2.inner_def,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mul_ae ν.toMeasure (fun σ => F (shift (lift a) σ) / scale hF)
    ((measurable_lift hF a).div_const _) (unit_bound hF a) (timeTranslate hν ((a+b:ℕ):ℤ) y.val),
    timeTranslate_ae hν ((a+b:ℕ):ℤ) y.val] with σ h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply']
  change (scale hF : ℂ) * (conj (x.val σ) * (((F (shift (lift a) σ) / scale hF : ℝ) : ℂ) *
    y.val (shift (lift (a+b)) σ))) = _
  push_cast
  field_simp

/-- The reflected reading. -/
def flip (F : Observable) : Observable := fun σ => F (σ ∘ axisReflection 0 0)

theorem flip_bounded (hF : IsBoundedObservable F) : IsBoundedObservable (flip F) := by
  obtain ⟨C,hC⟩ := hF.2
  exact ⟨hF.1.comp (Scaling.Collision.Replica.Reflect.continuous_flip 0 0).measurable,C,fun σ => hC _⟩

private theorem pull {μ : Measure Config} {φ : Config → Config} (h : MeasurePreserving φ μ μ)
    {G : Config → ℂ} (hG : AEStronglyMeasurable G μ) : (∫ σ, G σ ∂μ) = ∫ σ, G (φ σ) ∂μ := by
  have hm : AEStronglyMeasurable G (μ.map φ) := by rwa [h.map_eq]
  exact (congrArg (fun m : Measure Config => ∫ σ, G σ ∂m) h.map_eq).symm.trans
    (integral_map h.measurable.aemeasurable hm)

theorem sandwich_adjoint : (sandwich hν hF a b).adjoint = sandwich hν (flip_bounded hF) b a := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_
  let φ (σ : Config) : Config := σ ∘ axisReflection 0 ((a+b:ℕ):ℤ)
  have hφ : MeasurePreserving φ ν.toMeasure ν.toMeasure :=
    Scaling.Collision.Replica.Reflect.flip_preserving hν 0 _
  have hmem (z : Whole ν) : AEStronglyMeasurable[face] z.val ν.toMeasure :=
    lpMeas.aestronglyMeasurable z
  -- on the face the reflection is the shift to the other plane
  have hface (z : Whole ν) : (fun σ => z.val (φ σ)) =ᵐ[ν.toMeasure]
      fun σ => z.val (shift (lift (a+b)) σ) := by
    let g := (hmem z).mk z.val
    have hg : ⇑z.val =ᵐ[ν.toMeasure] g := (hmem z).ae_eq_mk
    have hd : DependsOn g (Stiffness.Markov.level 0 0) :=
      dependsOn_of_observed (hmem z).stronglyMeasurable_mk.measurable
    have hs := Scaling.Thermal.Bond.shift_preserves hν (lift (a+b))
    filter_upwards [hφ.quasiMeasurePreserving.ae hg,hs.quasiMeasurePreserving.ae hg] with σ h₁ h₂
    rw [h₁,h₂]
    refine hd fun u hu => ?_
    have hu' : u 0 = 0 := hu
    change σ (axisReflection 0 ((a+b:ℕ):ℤ) u) = σ (lift (a+b) + u)
    congr 1
    funext i
    fin_cases i <;> simp [axisReflection,lift,hu']
  have hback (z : Whole ν) : (fun σ => z.val (shift (lift (a+b)) (φ σ))) =ᵐ[ν.toMeasure] z.val := by
    have h := hφ.quasiMeasurePreserving.ae_eq_comp (hface z)
    refine h.symm.trans (.of_eq ?_)
    funext σ
    change z.val ((σ ∘ axisReflection 0 _) ∘ axisReflection 0 _) = z.val σ
    congr 1
    exact Scaling.Collision.Replica.Reflect.flip_involutive 0 _ σ
  have hm (z : Whole ν) : AEStronglyMeasurable z.val ν.toMeasure := Lp.aestronglyMeasurable z.val
  have hs := Scaling.Thermal.Bond.shift_preserves hν (lift (a+b))
  have hG : AEStronglyMeasurable (fun σ => conj (x.val σ) *
      ((F (shift (lift a) σ) : ℂ) * y.val (shift (lift (a+b)) σ))) ν.toMeasure :=
    (Complex.continuous_conj.comp_aestronglyMeasurable (hm x)).mul
      ((Complex.measurable_ofReal.comp (measurable_lift hF a)).aestronglyMeasurable.mul
        ((hm y).comp_measurePreserving hs))
  have hr := pull hφ hG
  rw [← inner_conj_symm,sandwich_inner,sandwich_inner,hr,← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hface x,hback y] with σ h₁ h₂
  have hf : F (shift (lift a) (φ σ)) = flip F (shift (lift b) σ) := by
    refine congrArg F (funext fun u => ?_)
    change σ (axisReflection 0 ((a+b:ℕ):ℤ) (lift a + u)) = σ (lift b + axisReflection 0 0 u)
    congr 1
    funext i
    fin_cases i
    · simp [axisReflection,lift]
      ring
    · simp [axisReflection,lift]
    · simp [axisReflection,lift]
  rw [h₁,h₂,hf,Nat.add_comm b a,map_mul,map_mul,Complex.conj_conj,Complex.conj_ofReal]
  ring

variable {s : ℕ}

theorem box_band {u : Site} (h : u ∈ (box s : Set Site)) : u ∈ {u : Site | |u 0| ≤ (s:ℤ)} :=
  abs_le.mpr ((PhaseDiagram.Pressure.box_mem_iff _ _).mp h 0)

/-- The product of a reading and a later function is read by the sandwich. -/
theorem sandwich_observe (hd : DependsOn F {u : Site | |u 0| ≤ (s:ℤ)}) (ha : s ≤ a) (hb : s ≤ b)
    {V : Config → ℂ} (hV : Measurable[observed 2 (upper 0 0)] V) (bV : Bounded V)
    (hm : Measurable fun σ => (F (shift (lift a) σ) : ℂ) * V (shift (lift (a+b)) σ))
    (hB : Bounded fun σ => (F (shift (lift a) σ) : ℂ) * V (shift (lift (a+b)) σ)) :
    sandwich hν hF a b (observe ν V (hV.mono (observed_le 2 _) le_rfl) bV) =
      observe ν (fun σ => (F (shift (lift a) σ) : ℂ) * V (shift (lift (a+b)) σ)) hm hB := by
  have hc : (scale hF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos hF).ne'
  have hu {S : Set Site} (hS : ∀ u : Site, |u 0| ≤ (s:ℤ) → lift a + u ∈ S) :
      Measurable[observed 2 S] fun σ => F (shift (lift a) σ) / scale hF := by
    refine measurable_observed ((measurable_lift hF a).div_const _) fun σ τ he => ?_
    exact congrArg (· / scale hF) (hd fun u hu => he _ (hS u hu))
  let D : SlabRead (a+b) :=
    { value := fun σ => F (shift (lift a) σ) / scale hF
      lower_read := hu fun u h => by
        have := abs_le.mp h
        change (lift a + u) 0 ≤ ((a+b:ℕ):ℤ)
        simp only [lift,Pi.add_apply,Pi.single_eq_same]
        omega
      upper_read := hu fun u h => by
        have := abs_le.mp h
        change 0 ≤ (lift a + u) 0
        simp only [lift,Pi.add_apply,Pi.single_eq_same]
        omega
      bound := unit_bound hF a }
  have h := D.apply_project (hν := hν) V hV bV
  rw [sandwich,smul_apply]
  refine (congrArg ((scale hF : ℂ) • ·) h.symm).trans ?_
  refine (map_smul (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto (scale hF : ℂ) _).symm.trans ?_
  refine congrArg (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto (Lp.ext ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Recovery.Plane.Sheet.Mirror.Time.readLp_ae ν (fun σ => D.complex σ * translate (a+b:ℕ) V σ)
      (D.future.mul (Recovery.Plane.Sheet.Mirror.Time.future_after_nonneg hV)) (D.bounded.mul (bV.comp _)),
    (bounded_memLp ν hm hB).coeFn_toLp] with σ h₁ h₂
  rw [Pi.smul_apply,h₁,h₂]
  change (scale hF : ℂ) * (((F (shift (lift a) σ) / scale hF : ℝ) : ℂ) * V (shift (lift (a+b)) σ)) = _
  push_cast
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
