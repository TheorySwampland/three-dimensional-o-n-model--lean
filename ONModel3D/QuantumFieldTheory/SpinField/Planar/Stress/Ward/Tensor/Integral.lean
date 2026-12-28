module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Uniform.Space

/-!
# Integrating at the cutoff derivative

The transition set is compact and separated from every insertion.
The double correlation outside it is zero almost everywhere, with
no condition on the values at coincident points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open scoped Topology ContDiff

namespace StressAction

variable {n : ℕ}

open Insertion.Radial (Index coefficient dir)
open Fixed.Shell.Visitor (labels)

variable {K : Kernel 2} {Δ B t : ℝ} {y : Config 2 (n+1)}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

open Shear.Single (ordered)
open Single (Fields localCharge current Captures)

variable {G : ScalarStressKernel 2 (Fin 2)} {L : Set (Point 2)}

def band (g : Point 2 → ℝ) : Set (Point 2) := tsupport (fderiv ℝ g)

theorem compact_band (hc : HasCompactSupport g) : IsCompact (band g) :=
  (show IsCompact (tsupport g) from hc).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_fderiv_subset ℝ)

theorem band_separated (hy : Function.Injective y)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h₀ : g =ᶠ[𝓝 (y 0)] fun _ => 1)
    (he : ∀ j : Fin n, g =ᶠ[𝓝 (y j.succ)] fun _ => 0) :
    ∀ x ∈ band g, Function.Injective (Fin.cons x y) := by
  have ht : Captures g y 0 := by
    refine ⟨hg, hc, fun j => ?_⟩
    cases j using Fin.cases with
    | zero => simpa only [ite_true] using h₀
    | succ j => simpa only [Fin.succ_ne_zero, ite_false] using he j
  exact ht.gradient hy

theorem continuous_weight (hg : ContDiff ℝ ∞ g) (hV : ContDiff ℝ ∞ V) :
    Continuous (weight V g) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).mul
    ((continuous_apply b).comp hV.continuous)

def fluxDensity (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (z : Config 2 n) (V : Point 2 → Point 2) (g : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ∑ a, current G l z V a x * fderiv ℝ g x (axis a)

theorem flux_eq (hG : Fields G) (l : Fin n → Fin 2)
    {z : Config 2 n} {x : Point 2} (hi : Function.Injective (Fin.cons x z)) :
    fluxDensity G l z V g x = word G (weight V g x) l (Fin.cons x z) := by
  rw [word, entry_expansion hG.stress l hi]
  simp only [fluxDensity, current, weight, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem flux_continuous (hG : Fields G) (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g)
    (l : Fin n → Fin 2) (z : Config 2 n)
    (hi : ∀ x ∈ L, Function.Injective (Fin.cons x z)) :
    ContinuousOn (fluxDensity G l z V g) L := by
  refine continuousOn_finsetSum _ fun a _ => ContinuousOn.mul ?_
    (((hg.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
  exact fun x hx => (hG.current_smooth l (hi x hx) hV a).continuousAt.continuousWithinAt

theorem localCharge_eq (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (z : Config 2 n) (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    localCharge G l z V g = ∫ x in band g, fluxDensity G l z V g x := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  have he : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp only [he, zero_apply, mul_zero, Finset.sum_const_zero]

theorem pairCharge_eq (hG : Fields (ordered K Δ B)) (A : Tensor) (l : Fin n → Fin 2)
    (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hi : ∀ x ∈ band g, ∀ i, Function.Injective (Fin.cons x (pairPoints t y i))) :
    ContinuousOn (fun x => pairWord K Δ B t A l y (weight V g x) x) (band g) ∧
    (∫ x in band g, pairWord K Δ B t A l y (weight V g x) x) = pairCharge K Δ B t A l y V g := by
  let F (i : Index) (x : Point 2) := coefficient Δ B t A i *
    fluxDensity (ordered K Δ B) (labels l i) (pairPoints t y i) V g x
  have hf (i) : ContinuousOn (F i) (band g) :=
    continuousOn_const.mul (flux_continuous hG hV hg _ _ fun x hx => hi x hx i)
  have he : Set.EqOn (fun x => pairWord K Δ B t A l y (weight V g x) x)
      (fun x => ∑ i, F i x) (band g) := by
    intro x hx
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (coefficient Δ B t A i * ·) (flux_eq hG _ (hi x hx i)).symm
  refine ⟨(continuousOn_finsetSum _ (fun i _ => hf i)).congr he, ?_⟩
  have hL := compact_band hc
  rw [setIntegral_congr_fun hL.measurableSet he,
    integral_finsetSum _ (fun i _ => (hf i).integrableOn_compact hL)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localCharge_eq]
  exact integral_const_mul _ _

theorem double_restrict (hG : G.IsConservedTraceless) (A : Tensor)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (V : Point 2 → Point 2)
    (g : Point 2 → ℝ) :
    (∫ x in band g, double G A l y (weight V g x) x) =
      ∫ x, double G A l y (weight V g x) x := by
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  have hi : ∀ᵐ x : Point 2, ∀ j, x ≠ y j := ae_all_iff.mpr fun j => volume.ae_ne (y j)
  filter_upwards [hi] with x hx hn
  have hd : Function.Injective (Fin.cons x y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
    rintro ⟨j,hj⟩
    exact hx j hj.symm
  have hlin := (hG (n+2) (Fin.cons (.inr 0) (Fin.cons (.inr A) (.inl ∘ l)))
    (Fin.cons x y) hd 0).1
  simp only [Fin.cons_zero, Fin.update_cons_zero] at hlin
  have he : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport hn
  have hw : weight V g x = 0 := by
    ext a b
    simp only [weight, he, zero_apply, zero_mul, Matrix.zero_apply]
  rw [hw]
  exact hlin.map_zero

end StressAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
