module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.FiniteDifference
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Iterated derivatives along a list of directions

The list of directions is applied from the last entry to the first, as
for position derivatives. For a map into a Hilbert space the square of
such a derivative is a derivative of its Gram kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Filter QFTInfra.Foundation
open scoped Topology ContDiff RealInnerProductSpace

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Differentiate along each direction of the list, the first one last. -/
def along (L : List E) (f : E → F) : E → F :=
  L.foldr (fun v g x => fderiv ℝ g x v) f

@[simp] theorem along_nil (f : E → F) : along [] f = f := rfl

theorem along_cons (v : E) (L : List E) (f : E → F) :
    along (v :: L) f = fun x => fderiv ℝ (along L f) x v := rfl

theorem along_cons_apply (v : E) (L : List E) (f : E → F) (x : E) :
    along (v :: L) f x = fderiv ℝ (along L f) x v := rfl

theorem along_append (L M : List E) (f : E → F) : along (L ++ M) f = along L (along M f) := by
  simp only [along, List.foldr_append]

theorem partial_eq_along {d n : ℕ} (I : List (Fin n × Fin (d+1))) (f : Config d n → ℝ) :
    partialDerivatives I f =
      along (I.map fun p => (Pi.single p.1 (Pi.single p.2 1) : Config d n)) f := by
  induction I with
  | nil => rfl
  | cons p I ih =>
    rw [List.map_cons, along_cons, ← ih]
    rfl

variable {f g : E → F} {U : Set E} {x : E}

theorem along_congr (hU : IsOpen U) (h : Set.EqOn f g U) (L : List E) :
    Set.EqOn (along L f) (along L g) U := by
  induction L with
  | nil => exact h
  | cons v L ih =>
    intro x hx
    simp only [along_cons, (ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

theorem along_smooth (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : List E) :
    ContDiffOn ℝ ∞ (along L f) U := by
  induction L with
  | nil => exact hf
  | cons v L ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem along_differentiable (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : List E)
    (hx : x ∈ U) : DifferentiableAt ℝ (along L f) x :=
  ((along_smooth hU hf L).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem along_eq (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : List E) :
    ∀ x ∈ U, along L f x = iteratedFDeriv ℝ L.length f x L.get := by
  induction L with
  | nil => intro x _; simp
  | cons v L ih =>
    intro x hx
    have he : along L f =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ L.length f y L.get := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ L.length f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    rw [along_cons_apply, he.fderiv_eq]
    refine Eq.trans ?_ (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x)
      (n := L.length) (v :: L).get).symm
    have hc := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin L.length => E) F
      L.get).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] F => T v) hc

theorem along_norm (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : List E) (hx : x ∈ U) :
    ‖along L f x‖ ≤ ‖iteratedFDeriv ℝ L.length f x‖ * (L.map norm).prod := by
  rw [along_eq hU hf L x hx]
  refine ((iteratedFDeriv ℝ L.length f x).le_opNorm _).trans_eq ?_
  congr 1
  rw [← List.prod_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map L norm

/-- Continuous linear maps commute with the derivatives. -/
theorem along_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : List E) :
    Set.EqOn (along L fun y => T (f y)) (fun y => T (along L f y)) U := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons v L ih =>
    intro x hx
    have hd := along_differentiable hU hf L hx
    have he := (ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    have hc := (T.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    simp only [along_cons, he]
    exact congrArg (fun A : E →L[ℝ] G => A v) hc

/-- An affine change of variables acts on the directions. -/
theorem along_affine {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (A : D →L[ℝ] E)
    (b : E) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (L : List D) :
    ∀ y : D, A y + b ∈ U →
      along L (fun y => f (A y + b)) y = along (L.map A) f (A y + b) := by
  have ho : IsOpen {y | A y + b ∈ U} := hU.preimage (by fun_prop)
  induction L with
  | nil => exact fun _ _ => rfl
  | cons v L ih =>
    intro y hy
    have he : along L (fun y => f (A y + b)) =ᶠ[𝓝 y] fun y => along (L.map A) f (A y + b) := by
      filter_upwards [ho.mem_nhds hy] with w hw using ih w hw
    have hd := along_differentiable hU hf (L.map A) hy
    have ha : HasFDerivAt (fun y => A y + b) A y := A.hasFDerivAt.add_const b
    have hc := (hd.hasFDerivAt.comp y ha).fderiv
    rw [along_cons_apply, he.fderiv_eq, List.map_cons, along_cons_apply]
    exact congrArg (fun T : D →L[ℝ] F => T v) hc

theorem along_sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (c : ι → ℝ) (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (L : List E) :
    Set.EqOn (along L fun y => ∑ i ∈ s, c i • f i y)
      (fun y => ∑ i ∈ s, c i • along L (f i) y) U := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons v L ih =>
    intro x hx
    have he := (ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    have hd (i) := along_differentiable hU (hf i) L hx
    have hc := (HasFDerivAt.fun_sum (u := s)
      fun i _ => (hd i).hasFDerivAt.fun_const_smul (c i)).fderiv
    simp only [along_cons, he, hc]
    simp

/-- Differentiate a Gram kernel once in each argument for every direction. -/
def double (L : List E) : List (E × E) := L.flatMap fun v => [(v, 0), (0, v)]

theorem along_gram {s : E → H} (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U) (L : List E) :
    ∀ p ∈ U ×ˢ U, along (double L) (fun p : E × E => ⟪s p.1, s p.2⟫) p =
      ⟪along L s p.1, along L s p.2⟫ := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons v L ih =>
    have hd (x) (hx : x ∈ U) := (along_differentiable hU hs L hx).hasFDerivAt
    have h₁ : ∀ p ∈ U ×ˢ U, along ((0, v) :: double L) (fun p : E × E => ⟪s p.1, s p.2⟫) p =
        ⟪along L s p.1, along (v :: L) s p.2⟫ := by
      intro p hp
      have he : along (double L) (fun p : E × E => ⟪s p.1, s p.2⟫) =ᶠ[𝓝 p]
          fun p => ⟪along L s p.1, along L s p.2⟫ := by
        filter_upwards [(hU.prod hU).mem_nhds hp] with q hq using ih q hq
      have hc := (((hd _ hp.1).comp p hasFDerivAt_fst).inner ℝ
        ((hd _ hp.2).comp p hasFDerivAt_snd)).fderiv
      rw [along_cons_apply, he.fderiv_eq]
      refine (congrArg (fun T : E × E →L[ℝ] ℝ => T (0, v)) hc).trans ?_
      simp [along_cons, fderivInnerCLM_apply]
    intro p hp
    have he : along ((0, v) :: double L) (fun p : E × E => ⟪s p.1, s p.2⟫) =ᶠ[𝓝 p]
        fun p => ⟪along L s p.1, along (v :: L) s p.2⟫ := by
      filter_upwards [(hU.prod hU).mem_nhds hp] with q hq using h₁ q hq
    have hd' := (along_differentiable hU hs (v :: L) hp.2).hasFDerivAt
    have hc := (((hd _ hp.1).comp p hasFDerivAt_fst).inner ℝ
      (hd'.comp p hasFDerivAt_snd)).fderiv
    change along ((v, 0) :: (0, v) :: double L) _ p = _
    rw [along_cons_apply, he.fderiv_eq]
    refine (congrArg (fun T : E × E →L[ℝ] ℝ => T (v, 0)) hc).trans ?_
    simp [along_cons, fderivInnerCLM_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
