module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall

/-!
# Physical reflection of arbitrary local readings

No spatial character is imposed. The same reflected source can
be used at every separation of the two evaluating centers.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Construction.Displacement (inBox_bounded mirror_antitone)
open Shell (mirror mirror_sq mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

open QFTInfra.LatticeMaximalCorrelation (Normal)

def flip (X : Observable) : Observable := fun σ => X (σ ∘ axisReflection 2 0)

theorem flip_support (h : DependsOn X (box t : Set Site)) :
    DependsOn (flip X) (box t : Set Site) := by
  intro σ τ he
  refine h fun y hy => he _ ?_
  rw [axis_eq]
  exact signedPermutation_mem_box _ _ hy

theorem flip_prediction (X : Observable) (t : ℕ) :
    prediction (flip X) t = prediction X t := by
  unfold flip
  rw [axis_eq]
  exact prediction_signedPermutation ..

def reflected (V : PointSource n) : PointSource n where
  X j := flip (V.X j)
  r := V.r
  bounded j := (V.bounded j).reindex _
  support j := flip_support (V.support j)
  shrinks := V.shrinks

theorem reflected_degree (h : V.Degree p) : (reflected V).Degree p := by
  obtain ⟨C, hC, hh⟩ := h
  refine ⟨C, hC, ?_⟩
  simpa only [reflected, flip_prediction] using hh

theorem reflected_singlet (h : V.Singlet) : (reflected V).Singlet := by
  intro j
  refine ⟨(reflected V).bounded j, ⟨_, (reflected V).support j⟩, ?_⟩
  intro O σ τ hστ
  exact (h j).orthogonal O (σ ∘ axisReflection 2 0) (τ ∘ axisReflection 2 0) (fun _ => hστ _)

def form (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (X Y : Observable) : ℝ :=
  ∫ σ, X σ * Y (σ ∘ axisReflection 2 (2*s)) ∂ν.toMeasure

theorem form_comm (hν : IsFreeBoundaryState betaChi ν) (s : ℕ)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    form ν s X Y = form ν s Y X := by
  simpa only [form, Displacement.axis, Normal.axis_mirror] using!
    Displacement.Report.reflect_comm hν hX hY s

theorem form_add (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z') :
    form ν s (X + Y) Z' = form ν s X Z' + form ν s Y Z' := by
  simp only [form, Pi.add_apply, add_mul]
  exact integral_add ((hX.mul (hZ.reindex _)).integrable ν) ((hY.mul (hZ.reindex _)).integrable ν)

theorem form_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (X Y : Observable) (b : ℝ) : form ν s (b • X) Y = b * form ν s X Y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem form_mixed (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (X Y : Observable) :
    form ν s X Y = mixed ν X (flip Y) 0 (twice s) := by
  have hz (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext i
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have he (σ : SpinConfiguration 2) : σ ∘ axisReflection 2 (2*s) =
      QFTInfra.Lattice.MaximalCorrelation.translate (twice s) σ ∘ axisReflection 2 0 := by
    funext y
    apply congrArg σ
    funext i
    by_cases hi : i = 2
    · subst i
      simp [twice, axisReflection, sub_eq_add_neg]
    · simp [twice, axisReflection, hi]
  simp only [form, mixed, flip, hz, he]

theorem form_sq (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) (ht : t ≤ s) :
    form ν s X X = mirror ν X s ^ 2 :=
  (mirror_sq hν hX.1 (inBox_bounded ν hX hx).memLp hx ht).symm

theorem form_anti (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) (ht : t ≤ s)
    {r : ℕ} (hr : s ≤ r) : form ν r X X ≤ form ν s X X := by
  rw [form_sq hν hX hx ht, form_sq hν hX hx (ht.trans hr)]
  exact pow_le_pow_left₀ (mirror_nonneg ..) (mirror_antitone hν (inBox_bounded ν hX hx) ht hr) 2

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
