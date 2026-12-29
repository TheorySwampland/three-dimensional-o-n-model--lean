module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Word
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! # Derivatives in one insertion

A derivative at one position is unchanged by a permutation of the
insertions and commutes with the replacement of another insertion by
finitely many magnetic pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff


variable {ι : Type} [Fintype ι] {Δ Bj Bt : ℝ} {P : Current.Mixed}
  {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ}

theorem isOpen_distinct (n : ℕ) : IsOpen {x : Config 2 n | Injective x} :=
  Stress.Fixed.Construction.isOpen_injective_config n

theorem differentiable_word (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) : DifferentiableAt ℝ (G n l) x :=
  ((hs.smooth n l).contDiffAt ((isOpen_distinct n).mem_nhds hx)).differentiableAt (by simp)

/-- Equality at separated configurations passes to the first derivative. -/
theorem fderiv_congr {F H : Config 2 n → ℝ} (h : ∀ x : Config 2 n, Injective x → F x = H x)
    {x : Config 2 n} (hx : Injective x) : fderiv ℝ F x = fderiv ℝ H x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_distinct n).mem_nhds hx] with y hy using h y hy

/-- Moving one point is moving the configuration in its slot. -/
theorem fderiv_insert (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) (v : Point 2) :
    fderiv ℝ (fun y : Point 2 => G n l (update x i y)) (x i) v =
      fderiv ℝ (G n l) x (Pi.single i v) := by
  have hd : HasFDerivAt (G n l) (fderiv ℝ (G n l) x) (update x i (x i)) := by
    rw [update_eq_self]
    exact (differentiable_word hs l hx).hasFDerivAt
  have hc := (hd.comp (x i) (hasFDerivAt_update x (x i))).fderiv
  refine (congrArg (fun L : Point 2 →L[ℝ] ℝ => L v) hc).trans ?_
  refine congrArg (fderiv ℝ (G n l) x) ?_
  funext k
  by_cases h : k = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Relabel the insertions in a derivative. -/
theorem fderiv_permute (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (π : Equiv.Perm (Fin n)) (i : Fin n) (v : Point 2) :
    fderiv ℝ (G n l) x (Pi.single i v) =
      fderiv ℝ (G n (l ∘ π)) (x ∘ π) (Pi.single (π.symm i) v) := by
  let L : Config 2 n →L[ℝ] Config 2 n :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (π k)
  have he : fderiv ℝ (G n l) x = fderiv ℝ (G n (l ∘ π) ∘ L) x :=
    fderiv_congr (fun y hy => (hs.permutation n l y hy π).symm) hx
  have hd : DifferentiableAt ℝ (G n (l ∘ π)) (L x) :=
    differentiable_word hs (l ∘ π) (hx.comp π.injective)
  rw [he, fderiv_comp x hd L.differentiableAt, L.fderiv]
  refine congrArg (fderiv ℝ (G n (l ∘ π)) (x ∘ π)) ?_
  funext k
  change (Pi.single i v : Config 2 n) (π k) = (Pi.single (π.symm i) v : Config 2 n) k
  by_cases h : π k = i
  · subst h
    rw [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun hk => h (by rw [hk, Equiv.apply_symm_apply])]

/-- The linear part of the replacement of the first point by two points. -/
def spreadLinear (n : ℕ) : Config 2 (n+1) →L[ℝ] Config 2 (n+2) :=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.proj 0)
    (Fin.cons (ContinuousLinearMap.proj 0) fun k => ContinuousLinearMap.proj k.succ))

theorem spread_derivative (u : Point 2) (x : Config 2 (n+1)) :
    HasFDerivAt (spread u) (spreadLinear n) x := by
  have hp (k : Fin (n+1)) : HasFDerivAt (fun y : Config 2 (n+1) => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => Point 2) k) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => Point 2) k).hasFDerivAt
  refine hasFDerivAt_pi.mpr fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · exact (hp 0).add_const u
  · exact (hp 0).sub_const u
  · exact hp i.succ

theorem spreadLinear_single (i : Fin n) (v : Point 2) :
    spreadLinear n (Pi.single i.succ v) = Pi.single i.succ.succ v := by
  have h₀ : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have h₁ : (0 : Fin (n+2)) ≠ i.succ.succ := (Fin.succ_ne_zero i.succ).symm
  have h₂ : (1 : Fin (n+2)) ≠ i.succ.succ := (Fin.succ_succ_ne_one i).symm
  funext k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · change (Pi.single i.succ v : Config 2 (n+1)) 0 = (Pi.single i.succ.succ v : Config 2 (n+2)) 0
    rw [Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₁]
  · change (Pi.single i.succ v : Config 2 (n+1)) 0 = (Pi.single i.succ.succ v : Config 2 (n+2)) 1
    rw [Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₂]
  · change (Pi.single i.succ v : Config 2 (n+1)) k.succ =
      (Pi.single i.succ.succ v : Config 2 (n+2)) k.succ.succ
    by_cases h : k = i
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne fun e => h (Fin.succ_injective _ e),
        Pi.single_eq_of_ne fun e => h (Fin.succ_injective _ (Fin.succ_injective _ e))]

/-- Differentiate all pairs of a rule in the position of a spectator. -/
theorem fderiv_value (hs : IsSplit Δ Bj Bt P Q G) (R : Rule ι) (h : ℝ) (l : Fin n → Label)
    {x : Config 2 (n+1)} (hx : ∀ i, Injective (spread (h • R.direction i) x)) (k : Fin n)
    (v : Point 2) :
    fderiv ℝ (R.value G h l) x (Pi.single k.succ v) =
      R.amplitude h * ∑ i, R.weight i * fderiv ℝ (G (n+2) (R.word i l))
        (spread (h • R.direction i) x) (Pi.single k.succ.succ v) := by
  have hd (i : ι) := ((differentiable_word hs (R.word i l) (hx i)).hasFDerivAt.comp x
    (spread_derivative (h • R.direction i) x)).const_mul (R.weight i)
  have hc := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i).const_mul
    (R.amplitude h)).fderiv
  refine (congrArg (fun L : Config 2 (n+1) →L[ℝ] ℝ => L (Pi.single k.succ v)) hc).trans ?_
  simp only [smul_apply, sum_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    spreadLinear_single]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
