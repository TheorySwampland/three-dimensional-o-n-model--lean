module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic

/-! The reflected Gram matrix of sampled magnetic words has a limit
entry by entry. Reflection is taken on the original integer lattice
before passing to the physical positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {c : Part} {n : ℕ → ℕ} {Z : Gap.Local c n} {m : ℕ}
    {ι : Type} [Fintype ι] {X : Observable} {t : ℤ}

theorem planeMirror_injective (ρ : ℝ) : Function.Injective (planeMirror ρ) :=
  fun _ _ h => Mirror.frame_injective (add_right_cancel h)

theorem planeMirror_below (a : PlaneWord ρ) (i : Fin a.length) :
    planeMirror ρ (a.point i) 0 < ρ / 2 := by
  change (Mirror.frame.mulVec (a.point i) + ρ • axisTime) 0 < _
  rw [Pi.add_apply, Mirror.frame_mulVec, ite_eq_left rfl, Pi.smul_apply,
    smul_eq_mul, axisTime_zero]
  linarith only [a.above i]

theorem plane_distinct (a b : PlaneWord ρ) :
    Function.Injective (Fin.append (planeMirror ρ ∘ a.point) b.point) :=
  Fin.append_injective_iff.mpr ⟨(planeMirror_injective ρ).comp a.distinct, b.distinct,
    fun i j he => ((planeMirror_below a i).trans (b.above j)).ne (congrFun he 0)⟩

def pairSites (k : ℕ) (a b : PlaneWord ρ) : Fin (a.length + b.length) → Site :=
  Fin.append (axisReflection 0 (level ρ k) ∘ sites k a) (sites k b)

theorem pairSites_limit (hρ : 0 < ρ) (a b : PlaneWord ρ) :
    Tendsto (fun k => position (mesh k) ∘ pairSites k a b) atTop
      (𝓝 (Fin.append (planeMirror ρ ∘ a.point) b.point)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply, pairSites, Fin.append_left]
    exact tendsto_pi_nhds.mp (mirror_sites_limit hρ a) i
  | right i =>
    simp only [Function.comp_apply, pairSites, Fin.append_right]
    exact tendsto_pi_nhds.mp (sites_limit b) i

def samplePair (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (k : ℕ) (a b : PlaneWord ρ) : ℝ :=
  ∫ σ, sample z k a (σ ∘ axisReflection 0 (level ρ k)) * sample z k b σ ∂ν.toMeasure

theorem samplePair_eq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (k : ℕ) (a b : PlaneWord ρ) :
    samplePair ν z k a b = (z (mesh k)).val ^ (a.length + b.length) *
      spinMoment ν (Fin.append a.label b.label) (pairSites k a b) := by
  rw [samplePair, spinMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  let l : Fin (a.length + b.length) → Fin 2 := Fin.append a.label b.label
  change _ = (z (mesh k)).val ^ (a.length + b.length) *
    ∏ j, (σ (pairSites k a b j)).val (l j)
  have h₁ (i : Fin a.length) : l (Fin.castAdd b.length i) = a.label i := Fin.append_left _ _ _
  have h₂ (i : Fin b.length) : l (Fin.natAdd a.length i) = b.label i := Fin.append_right _ _ _
  simp only [sample, spinWord, Finset.prod_mul_distrib, Fin.prod_const, Fin.prod_univ_add,
    pairSites, Function.comp_apply, Fin.append_left, Fin.append_right, pow_add, h₁, h₂]
  ring

theorem samplePair_limit (hm : ∀ m, HasSpinKernelLimit ν z K m)
    (hρ : 0 < ρ) (a b : PlaneWord ρ) :
    Tendsto (fun k => samplePair ν z k a b) atTop (𝓝 (planePair K ρ a b)) := by
  simp only [samplePair_eq]
  exact hm _ _ _ (plane_distinct a b) mesh mesh_vanishing _ (pairSites_limit hρ a b)

/-- Linear combination of sampled magnetic words, allowing different arities. -/
def probe (z : Spacing → Spacing) (k : ℕ) (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    Observable := fun σ => ∑ i, w i * sample z k (a i) σ

theorem sample_bounded (z : Spacing → Spacing) (k : ℕ) (a : PlaneWord ρ) :
    IsBoundedObservable (sample z k a) := spinWord_bounded _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
