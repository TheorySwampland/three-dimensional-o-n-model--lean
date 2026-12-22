module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Cutoffs
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Rigidity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngularStep

/-! Sort labels together with their points on the two available time axes. Local angular estimates use the exponent of the harmonic profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (GenericProjectedConfig planeRotation_swap_apply planeConfigRotation_add
   exists_strictMono_time_reindex ae_genericProjectedConfig planeRotation_zero)
open Critical.Rotation (generic_chart chart_eq_of_ae)
open Long.Profile (gain gain_gt gain_lt)
variable [f.NeBot] {h : Limit.Joint ν η f v}
open Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (angularOrderedSplit exists_angularOrderedSplit_margin angularOrderedSplit_reconstruct)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (AngularPhysicalMargin)

def Ordered (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ)
    (f : Filter α) (v : α → ℕ) (n : ℕ) :=
  ∀ (a : Fin n → Tag) (i j : Fin 3) (hij : i ≠ j) (y : Config 2 n),
    StrictMono (fun b => y b i) →
    Strip.At (2*gain η) (fun s => (eval ν f v a (planeConfigRotation i j hij s y) : ℂ)) 0

theorem ordered (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8) (k : ℕ)
    (hi : PlaneInvariant (realKernel ν f v) (2*k)) : Ordered ν η f v (2*k+2) := by
  intro a i j hij x hx
  let D := angularOrderedSplit i x
  obtain ⟨r,γ,hr,hγ,hgap⟩ := exists_angularOrderedSplit_margin hij hx
  have hs : AngularPhysicalMargin D i j (2*(r/2)) γ := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hgap
  obtain ⟨E⟩ := ends h hi hij D a (half_pos hr) hγ hs
  have hh := (E.cutoffs hη hη' hij hγ hs).strip (half_pos hr) (by linarith [gain_gt hη'])
  simpa only [D,angularOrderedSplit_reconstruct] using hh

theorem Ordered.at_axis (ho : Ordered ν η f v n) (h : Limit.Joint ν η f v)
    (l : Fin n → Tag) (hij : i ≠ j) (x : Config 2 n) (t : ℝ)
    (hx : ∀ s, planeConfigRotation i j hij s x ∈ chart n)
    (hi : Injective fun a => planeConfigRotation i j hij t x a i) :
    Strip.At (2*gain η) (fun s => (eval ν f v l (planeConfigRotation i j hij s x) : ℂ)) t := by
  let y := planeConfigRotation i j hij t x
  obtain ⟨π,hπ⟩ := exists_strictMono_time_reindex i y hi
  refine (ho (l ∘ π) i j hij (y ∘ π) hπ).shift ?_
  intro s
  have he : planeConfigRotation i j hij (s-t) (y ∘ π) =
      planeConfigRotation i j hij s x ∘ π := by
    have ht := planeConfigRotation_add i j hij (s-t) t x
    rw [sub_add_cancel] at ht
    exact congrArg (fun z : Config 2 n => z ∘ π) ht.symm
  exact congrArg Complex.ofReal ((congrArg (eval ν f v (l ∘ π)) he).trans (Insertion.reorder h π l (chart_injective (hx s))))

theorem Ordered.generic (ho : Ordered ν η f v n) (h : Limit.Joint ν η f v)
    (l : Fin n → Tag) (hij : i ≠ j) {x : Config 2 n} (hx : GenericProjectedConfig i j x) :
    ∀ t, Strip.At (2*gain η) (fun s => (eval ν f v l (planeConfigRotation i j hij s x) : ℂ)) t := by
  intro t
  have hc := generic_chart hx hij
  rcases hx.injective_projection_or hij t with hi | hj
  · exact ho.at_axis h l hij x t hc hi
  have hrev (s : ℝ) :
      planeConfigRotation j i hij.symm (-s) x = planeConfigRotation i j hij s x :=
    funext fun a => planeRotation_swap_apply hij s (x a)
  have hc' (s : ℝ) : planeConfigRotation j i hij.symm s x ∈ chart n := by
    simpa only [← hrev (-s),neg_neg] using hc (-s)
  have hj' : Injective fun a => planeConfigRotation j i hij.symm (-t) x a j := by
    rwa [hrev]
  exact (ho.at_axis h l hij.symm x (-t) hc' hj').reverse
    (fun s => congrArg (fun y => (eval ν f v l y : ℂ)) (hrev s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
