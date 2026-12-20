module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Gram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Partition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Cut

/-! Reflection of a finite Gram edge kernel on the dyadic torus.
All crossing bonds use the same two families of half-volume features.
See embedding/polynomial.md, lines 75–83. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace PolynomialField

open StatMech.FrontierA Periodic

variable {J : Type} [Fintype J] {N : ℕ+} {k : ℕ} {i : Fin 3}
  (F : J → C(ℝ × Spin N,ℝ))

def pairing (p q : ℝ × Spin N) : ℝ := ∑ j, F j p * F j q

theorem pairing_comm (p q : ℝ × Spin N) : pairing F p q = pairing F q p :=
  Finset.sum_congr rfl fun j _ => mul_comm (F j p) (F j q)

theorem continuous_pairing : Continuous (Function.uncurry (pairing F)) :=
  continuous_finsetSum _ fun j _ =>
    ((F j).continuous.comp continuous_fst).mul ((F j).continuous.comp continuous_snd)

def interior (v : Half k i → ℝ) : C(HalfConfig N k i,ℝ) :=
  ⟨fun η => inside (pairing F) (fun x : Half k i => (v x,η x)),
    (continuous_inside (k := k) (i := i) (continuous_pairing F)).comp
      (f := fun η : HalfConfig N k i => fun x => (v x,η x))
      (continuous_pi fun x => continuous_const.prodMk (continuous_apply x))⟩

omit [Fintype J] in
def boundary (v : Half k i → ℝ) (e : Cross k i) (j : J) : C(HalfConfig N k i,ℝ) :=
  ⟨fun η => F j (v (foot e),η (foot e)),
    (F j).continuous.comp (f := fun η : HalfConfig N k i => (v (foot e),η (foot e)))
      (continuous_const.prodMk (continuous_apply (foot e)))⟩

variable {K : ℝ → Spin N → Spin N → ℝ}
  (hF : ∀ p q : ℝ × Spin N, pairing F p q = K (p.1 - q.1) p.2 q.2)

include hF

theorem continuous_of_pairing (u : ℝ) : Continuous (Function.uncurry (K u)) := by
  have h := (continuous_pairing F).comp
    (f := fun p : Spin N × Spin N => ((u,p.1),((0 : ℝ),p.2)))
    ((continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  change Continuous (fun p : Spin N × Spin N => K u p.1 p.2)
  simpa only [Function.comp_def,Function.uncurry,hF,sub_zero] using h

theorem weight_cut (g : Fields 1 k) (η ζ : HalfConfig N k i) :
    weight K (g 0) (joinSpins N (halfEquiv k i) (η,ζ)) =
      interior F (lower i g 0) η * interior F (upper i g 0) ζ *
        ∏ e : Cross k i, ∑ j, boundary F (lower i g 0) e j η * boundary F (upper i g 0) e j ζ := by
  let u := fun x => (g 0 x, joinSpins N (halfEquiv k i) (η,ζ) x)
  have hw : weight K (g 0) (joinSpins N (halfEquiv k i) (η,ζ)) = edgeProduct (pairing F) u := by
    simp only [edgeProduct,u,hF,weight]
  have hu (x : Half k i) : u x.val = (lower i g 0 x,η x) :=
    Prod.ext rfl (joinSpins_left (halfEquiv k i) η ζ x)
  have hv (x : Half k i) : u (isingTorusReflectSite i x.val) = (upper i g 0 x,ζ x) :=
    Prod.ext rfl (joinSpins_right (halfEquiv k i) η ζ x)
  rw [hw,edgeProduct_cut (pairing_comm F) i u]
  simp only [hu,hv]
  rfl

theorem partition_halves (i : Fin 3) (g : Fields 1 k) :
    partition K (g 0) =
      gramIntegral (spinProduct N (Half k i))
        (interior F (lower i g 0)) (interior F (upper i g 0))
        (boundary F (lower i g 0)) (boundary F (upper i g 0)) := by
  have hm := joinSpins_preserving N (halfEquiv k i)
  have hi := (continuous_weight K (continuous_of_pairing F hF) (g 0)).integrable_of_hasCompactSupport
    (μ := spinProduct N (DyadicTorus k)) (.of_compactSpace _)
  rw [partition,← hm.integral_comp' (weight K (g 0))]
  refine (integral_prod _ (hm.integrable_comp_of_integrable hi)).trans ?_
  simp only [Function.comp_apply,weight_cut F hF,gramIntegral]

theorem partition_reflection (i : Fin 3) (g : Fields 1 k) :
    2 * partition K (g 0) ≤
      partition K (isingTorusPolarizeLower i (g 0)) +
      partition K (isingTorusPolarizeUpper i (g 0)) := by
  rw [partition_halves F hF i g,
    partition_halves F hF i (fun a => isingTorusPolarizeLower i (g a)),
    partition_halves F hF i (fun a => isingTorusPolarizeUpper i (g a)),
    lower_polarizeLower,upper_polarizeLower,lower_polarizeUpper,upper_polarizeUpper]
  exact gram_polarization _ _ _ _ _

theorem partition_le (g : DyadicTorus k → ℝ) :
    partition K g ≤ partition K (0 : DyadicTorus k → ℝ) :=
  partition_le_of_reflection K (fun i h => partition_reflection F hF i (fun _ => h)) g

end PolynomialField

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
