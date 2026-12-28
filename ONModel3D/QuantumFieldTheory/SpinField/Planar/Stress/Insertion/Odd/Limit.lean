module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Start.Geometry

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Reflect the actual sampled sites in the finite system. Rounding down
does not commute with inversion. The negative sites converge to the
antipodal word after changing mesh units, which suffices for the limit. -/
open NonGaussian Fixed Fixed.Construction Scaling
open QFTInfra.Field.CorrelationFunction
open Fixed.Construction.Visible
open Fixed.Construction.Visible.Endpoint

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

private theorem joint_distinct (x y : Word) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    Function.Injective (Fin.append ((256 : ℝ) • x.outer) (t • y.point)) := by
  refine Fin.append_injective_iff.mpr ⟨outer_injective x,
    (smul_right_injective (Point 2) ht.ne').comp y.distinct, ?_⟩
  intro i j he
  have ha := congrArg radius he
  rw [Pi.smul_apply, Pi.smul_apply, Geometry.radius_smul (by norm_num : (0 : ℝ) ≤ 256),
    Geometry.radius_smul ht.le] at ha
  have hb := mul_le_of_le_one_left (Geometry.radius_pos (y.nonzero j)).le hu
  linarith only [ha, hb, x.outside i, y.inside j]

private theorem joint_positions (n : ℕ) (x y : Word) :
    Tendsto (fun p => position (inverseWidth (outerWidth p n)) ∘
      Fin.append (centers (outerWidth p n) ((256 : ℝ) • x.outer)) (-centers p y.point)) atTop
      (𝓝 (Fin.append ((256 : ℝ) • x.outer) (((1 / 256 : ℝ) ^ n) • (-y.point)))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply, Fin.append_left]
    exact (tendsto_pi_nhds.mp (centers_limit ((256 : ℝ) • x.outer)) i).comp (grows n)
  | right i =>
    simp only [Function.comp_apply, Fin.append_right, Pi.smul_apply, Pi.neg_apply, position_neg_site]
    refine (tendsto_const_nhds.smul (tendsto_pi_nhds.mp (centers_limit y.point) i).neg).congr ?_
    intro p
    rw [Function.comp_apply, Magnetic.position_change (inverseWidth p)
      (inverseWidth (outerWidth p n)), outer_mesh, mul_div_cancel_right₀ _
        (inverseWidth p).property.ne',smul_neg]

private theorem change_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (n m : ℕ) :
    Tendsto (fun p => ((z (inverseWidth p)).val /
      (z (inverseWidth (outerWidth p n))).val)^m) atTop
      (𝓝 (energy Δ m ((1 / 256 : ℝ)^n))) := by
  let t : Spacing := ⟨(1 / 256 : ℝ)^n, pow_pos (by norm_num) _⟩
  refine (((tendsto_inverse_magnetic_ratio hν hS h t).comp tendsto_inverseWidth).pow m).congr ?_
  intro p
  have he : Dilation.mesh t (inverseWidth p) = inverseWidth (outerWidth p n) :=
    Subtype.ext (outer_mesh p n).symm
  simp only [Function.comp_apply, he]

private theorem raw_pair (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (x y : Word) (p q : ℕ+) :
    ((z (inverseWidth p)).val / (z (inverseWidth q)).val)^y.length *
      ((z (inverseWidth q)).val^(x.length + y.length) *
        spinMoment ν (Fin.append x.label y.label)
          (Fin.append (centers q ((256 : ℝ) • x.outer)) (-centers p y.point))) =
      ∫ σ, reflect (Endpoint.inner z p y) σ * Endpoint.outer z q x σ ∂ν.toMeasure := by
  rw [spinMoment, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hp : (∏ j, (σ (Fin.append (centers q ((256 : ℝ) • x.outer)) (-centers p y.point) j)).val
      (Fin.append x.label y.label j)) =
      (∏ i, (σ (centers q ((256 : ℝ) • x.outer) i)).val (x.label i)) *
      ∏ i, (σ ((-centers p y.point) i)).val (y.label i) := by
    rw [Fin.prod_univ_add]
    apply congrArg₂ (· * ·)
    · refine Finset.prod_congr rfl fun i _ => ?_
      erw [Fin.append_left, Fin.append_left]
    · refine Finset.prod_congr rfl fun i _ => ?_
      erw [Fin.append_right, Fin.append_right]
  dsimp only [reflect, Endpoint.inner, Endpoint.outer, Endpoint.raw, Function.comp_apply]
  erw [hp]
  simp only [Pi.neg_apply]
  have hq := (z (inverseWidth q)).property.ne'
  rw [div_pow, pow_add]
  field_simp

theorem tendsto_reflected (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (n : ℕ) (x y : Word) :
    Tendsto (fun p => ∫ σ, reflect (Endpoint.inner z p y) σ * Endpoint.outer z (outerWidth p n) x σ ∂ν.toMeasure)
      atTop (𝓝 (Endpoint.pairing K Δ n x (antipode y))) := by
  have ht : 0 < (1 / 256 : ℝ)^n := by positivity
  have hu : (1 / 256 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hm := (spinKernelLimit_of_conformal hν hS h _).tendsto (Fin.append x.label y.label)
    (joint_distinct x (antipode y) ht hu)
    (a := fun p => inverseWidth (outerWidth p n)) (mesh_limit.comp (grows n))
    (x := fun p => Fin.append (centers (outerWidth p n) ((256 : ℝ) • x.outer))
      (-centers p y.point)) (joint_positions n x y)
  exact ((change_unit hν hS h n y.length).mul hm).congr fun p =>
    raw_pair ν z x y p (outerWidth p n)

theorem pairing_eq {G : ScalarStressKernel 2 (Fin 2)}
    (hG : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ l) x = K m l x)
    (Δ : ℝ) (n : ℕ) (a b : Word) :
    Endpoint.pairing (spin G) Δ n a b = Endpoint.pairing K Δ n a b := by
  unfold Endpoint.pairing
  exact congrArg (_ * ·) (hG _ _ _ (joint_distinct a b (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))))

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
