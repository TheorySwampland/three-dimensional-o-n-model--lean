module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Gram.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Gram.Radius

/-!
# A positive-width stress product and its reflection

Expand both templates into magnetic endpoint pairs before taking the
mesh limit. No estimate on the unreflected ordinary second moment of a
stress is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Shell.Visitor (labels points sites physical)
open Insertion.Radial (Index dir)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open Sphere (planeMirror level)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B ρ d t : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {A : Tensor} {L : Set (Point 2)}

def block (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (x : Point 2) (y : Config 2 m) (t : ℝ) (j : ℕ) : Observable :=
  fun σ => physical Δ B z (mesh j) (width t j) A
    (QFTInfra.LatticeMaximalCorrelation.translate (Stencil.site (mesh j) x) σ) *
    spinWord z (mesh j) l (Stencil.site (mesh j) ∘ y) σ

def mirror (ρ : ℝ) (j : ℕ) : Site → Site := axisReflection 0 (level ρ j)

def magnetic (z : Spacing → Spacing) (l : Fin m → Fin 2)
    (x : Point 2) (y : Config 2 m) (t : ℝ) (j : ℕ) (i : Index) : Observable :=
  spinWord z (mesh j) (labels l i) (sites (width t j)
    (Stencil.site (mesh j) x, Stencil.site (mesh j) ∘ y) i)

def coeff (Δ B : ℝ) (A : Tensor) (t : ℝ) :=
  Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) A

def gram (K : Kernel 2) (Δ B ρ : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (x : Point 2) (y : Config 2 m) (t : ℝ) : ℝ :=
  ∑ i : Index, ∑ k : Index, coeff Δ B A t i * coeff Δ B A t k *
    K ((m+2)+(m+2)) (Fin.append (labels l i) (labels l k))
      (Fin.append (planeMirror ρ ∘ points t (x,y) i) (points t (x,y) k))

def product (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (j : ℕ)
    (F : Observable) : ℝ :=
  ∫ σ, F (σ ∘ mirror ρ j) * F σ ∂ν.toMeasure

theorem block_eq (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (x : Point 2) (y : Config 2 m) (t : ℝ) (j : ℕ) (σ : SpinConfiguration 2) :
    block z Δ B A l x y t j σ = ∑ i : Index,
      coeff Δ B A (spread (mesh j) (width t j)).val i * magnetic z l x y t j i σ :=
  physical_spinWord z Δ B _ _ _ _ _ _ _

theorem mirror_limit (hρ : 0 < ρ) (ht : 0 < t) (x : Point 2) (y : Config 2 m)
    (i : Index) :
    Tendsto (fun j => position (mesh j) ∘ (mirror ρ j ∘ sites (width t j)
      (Stencil.site (mesh j) x, Stencil.site (mesh j) ∘ y) i)) atTop
      (𝓝 (planeMirror ρ ∘ points t (x,y) i)) := by
  have hu : Tendsto (fun j => Shell.Visitor.locate (mesh j)
      (Stencil.site (mesh j) x, Stencil.site (mesh j) ∘ y)) atTop (𝓝 (x,y)) :=
    (Stencil.tendsto_site mesh_vanishing tendsto_const_nhds).prodMk_nhds
      (representatives mesh_vanishing y)
  have hh := Shell.Visitor.tendsto_sites (q := fun j =>
      (Stencil.site (mesh j) x, Stencil.site (mesh j) ∘ y))
    (Shell.Visitor.spread_tendsto mesh_vanishing ht) hu i
  refine tendsto_pi_nhds.mpr fun a => ?_
  simp only [Function.comp_apply, mirror, Sphere.position_mirror]
  exact (Mirror.frame_continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hh a)).add
    ((Sphere.level_limit hρ).smul_const Insertion.Radial.axisTime)

theorem magnetic_pair_limit (hm : ∀ k, HasSpinKernelLimit ν z K k)
    (hρ : 0 < ρ) (ht : 0 < t) (l : Fin m → Fin 2) (hh : Ready ρ t x y)
    (i k : Index) :
    Tendsto (fun j => pairing ν (fun σ => magnetic z l x y t j i (σ ∘ mirror ρ j))
        (magnetic z l x y t j k)) atTop
      (𝓝 (K ((m+2)+(m+2)) (Fin.append (labels l i) (labels l k))
        (Fin.append (planeMirror ρ ∘ points t (x,y) i) (points t (x,y) k)))) := by
  let w := fun a : Index =>
    (⟨m+2,labels l a,points t (x,y) a,(hh a).1,(hh a).2⟩ : Sphere.PlaneWord ρ)
  let u := fun j => (Stencil.site (mesh j) x, Stencil.site (mesh j) ∘ y)
  let Y := fun j a => sites (width t j) (u j) a
  let v := fun j => Fin.append (mirror ρ j ∘ Y j i) (Y j k)
  have hu : Tendsto (fun j => Shell.Visitor.locate (mesh j) (u j)) atTop (𝓝 (x,y)) :=
    (Stencil.tendsto_site mesh_vanishing tendsto_const_nhds).prodMk_nhds
      (representatives mesh_vanishing y)
  have hr := Shell.Visitor.tendsto_sites (q := u) (Shell.Visitor.spread_tendsto mesh_vanishing ht) hu k
  have hv : Tendsto (fun j => position (mesh j) ∘ v j) atTop
      (𝓝 (Fin.append (planeMirror ρ ∘ points t (x,y) i) (points t (x,y) k))) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    cases a using Fin.addCases with
    | left a =>
      simp only [v, Function.comp_apply, Fin.append_left]
      exact tendsto_pi_nhds.mp (mirror_limit hρ ht x y i) a
    | right a =>
      simp only [v, Function.comp_apply, Fin.append_right]
      exact tendsto_pi_nhds.mp hr a
  refine (hm ((m+2)+(m+2)) (Fin.append (labels l i) (labels l k)) _
    (Sphere.plane_distinct (w i) (w k)) mesh mesh_vanishing v hv).congr fun j => ?_
  simp only [spinMoment, ← integral_const_mul, pairing]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let L : Fin ((m+2)+(m+2)) → Fin 2 := Fin.append (labels l i) (labels l k)
  have h₁ (a : Fin (m+2)) : L (Fin.castAdd (m+2) a) = labels l i a := Fin.append_left _ _ _
  have h₂ (a : Fin (m+2)) : L (Fin.natAdd (m+2) a) = labels l k a := Fin.append_right _ _ _
  change (z (mesh j)).val ^ ((m+2)+(m+2)) * (∏ a, (σ (v j a)).val (L a)) = _
  simp only [magnetic, spinWord, Finset.prod_mul_distrib, Fin.prod_const, Fin.prod_univ_add,
    v, Y, u, Function.comp_apply, Fin.append_left, Fin.append_right, pow_add, h₁, h₂]
  ring

theorem product_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (z : Spacing → Spacing) (Δ B : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (x : Point 2) (y : Config 2 m) (t : ℝ) (j : ℕ) :
    let c := coeff Δ B A (spread (mesh j) (width t j)).val
    product ν ρ j (block z Δ B A l x y t j) = ∑ i : Index, ∑ k : Index,
      c i * c k * pairing ν (fun σ => magnetic z l x y t j i (σ ∘ mirror ρ j))
        (magnetic z l x y t j k) := by
  intro c
  have hb (i : Index) : IsBoundedObservable (magnetic z l x y t j i) := spinWord_bounded ..
  have hf (i k : Index) : Integrable (fun σ =>
      c i * c k * (magnetic z l x y t j i (σ ∘ mirror ρ j) * magnetic z l x y t j k σ))
      ν.toMeasure :=
    (((hb i).reindex (mirror ρ j)).mul (hb k)).integrable ν |>.const_mul _
  have he (σ : SpinConfiguration 2) :
      block z Δ B A l x y t j (σ ∘ mirror ρ j) * block z Δ B A l x y t j σ =
        ∑ i : Index, ∑ k : Index, c i * c k * (magnetic z l x y t j i (σ ∘ mirror ρ j) *
          magnetic z l x y t j k σ) := by
    rw [block_eq, block_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold c; ring
  simp only [product, he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hf i k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => hf i k)]
  simp only [integral_const_mul, pairing]

theorem product_limit (hm : ∀ k, HasSpinKernelLimit ν z K k)
    (hρ : 0 < ρ) (ht : 0 < t) (l : Fin m → Fin 2) (hh : Ready ρ t x y)
    (Δ B : ℝ) (A : Tensor) :
    Tendsto (fun j => product ν ρ j (block z Δ B A l x y t j)) atTop
      (𝓝 (gram K Δ B ρ A l x y t)) := by
  have hc (i : Index) : Tendsto (fun j => coeff Δ B A (spread (mesh j) (width t j)).val i)
      atTop (𝓝 (coeff Δ B A t i)) := by
    have hr := Shell.Visitor.spread_tendsto mesh_vanishing ht
    have he := ((hr.const_mul (Real.sqrt 2)).const_mul 2).rpow_const
      (p := 2 * Δ - 3) (Or.inl (by positivity))
    exact ((he.div_const 2).const_mul (-(3*Δ) / (8*Real.pi*B))).mul_const (weight A i.1 i.2.1)
  simp only [product_eq, gram]
  exact tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun k _ =>
    ((hc i).mul (hc k)).mul (magnetic_pair_limit hm hρ ht l hh i k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram
end
