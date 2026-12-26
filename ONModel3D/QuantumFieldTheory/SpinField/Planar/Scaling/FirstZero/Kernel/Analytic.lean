module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Density

/-! Real densities for the reconstructed joint moments. Products of real
unit bumps establish reality of the Euclidean section on distinct points.
Ordered recovery then applies to every separated complex test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Critical.Reconstruction Critical.Vacuum NonGaussian.Wick
open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {D : Reduced 2} {k : ℕ}

private theorem section_real (hm : RepresentsMoments μ M) (hos : IsOSMultiplet M)
    (he : D.OrderedRecovery M) (l : Fin (k+1) → Fin (2 : ℕ+)) (x : Config 2 (k+1)) :
    ((realSection D l x).re : ℂ) = realSection D l x := by
  by_cases hx : x ∈ CoincidenceLocus 2 (k+1)
  · simp [realSection_zero D l hx]
  have hsep : Function.Injective x := fun i j hij => by
    by_contra hn
    exact hx ⟨i,j,hn,hij⟩
  have ht := product_limit (realSection_analytic (coherent_of_ordered hos he) l).continuousOn
    hsep Rotation.radius_tendsto (Rotation.probes_bump x)
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  refine tendsto_nhds_unique ?_ ((Complex.continuous_im.tendsto _).comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_separate hsep Rotation.radius_tendsto (Rotation.probes_bump x)]
    with j hj
  let f := Rotation.probes x j
  have hv := (separated_tensor f (fun i => (Rotation.probes_bump x j i).hasCompactSupport)
    hj (Rotation.productTest f) (Rotation.productTest_apply f)).1
  have hr : M (k+1) l (Rotation.productTest f) =
      ∫ y, realSection D l y * Rotation.productTest f y :=
    realSection_recovers hos he l ⟨_,hv⟩
  change 0 = (∫ y, realSection D l y * Rotation.productTest f y).im
  rw [← hr,Rotation.moment_product hm,Complex.ofReal_im]

private noncomputable def sections (D : Reduced 2) : Kernel 2
  | 0, _, _ => 1
  | _+1, l, x => (realSection D l x).re

private theorem sections_analytic (hD : Coherent D) : Analytic (sections D) := by
  intro n l x hx
  cases n with
  | zero => exact analyticAt_const
  | succ k =>
    exact (Complex.reCLM.analyticAt _).comp (realSection_analytic hD l x hx)

/-- The real analytic representatives recover all separated tests of the
same multiplet, with the empty entry fixed by OS normalization. -/
theorem exists_analytic (hr : Reconstructs μ M W) :
    ∃ K : Kernel 2, RepresentsSeparated M K ∧ Analytic K := by
  obtain ⟨hm,hos,hw,hW,_⟩ := hr
  obtain ⟨D,rfl⟩ := exists_reduced (N := 2) hW
  have he := D.ordered_of_wick hw
  have hD := coherent_of_ordered hos he
  have ha := sections_analytic hD
  refine ⟨sections D,?_,ha⟩
  intro n l
  refine ⟨fun x hx => (ha n l x hx).contDiffAt.contDiffWithinAt,?_⟩
  intro f hc hs
  cases n with
  | zero =>
    have hvol : (volume : Measure (Config 2 0)) = Measure.dirac 0 :=
      Measure.volume_pi_eq_dirac (x := 0)
    simp only [sections,Complex.ofReal_one,one_mul,hvol,integral_dirac,hos.normalized,and_true]
    exact integrable_dirac eNorm_lt_top
  | succ k =>
    have hsub : tsupport ⇑f ⊆ (CoincidenceLocus 2 (k+1))ᶜ := fun _ hx =>
      Set.disjoint_left.mp hs hx
    have hv : VanishesOnDiagonal f := by
      intro m x hx
      exact Function.notMem_support.mp fun h => hsub (support_iteratedFDeriv_subset m h) hx
    simp only [sections,section_real hm hos he]
    exact ⟨SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      isClosed_CoincidenceLocus.isOpen_compl (hD.realSection_continuous l) (ψ := f) ⟨hc,hsub⟩,
      realSection_recovers hos he l ⟨_,hv⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
