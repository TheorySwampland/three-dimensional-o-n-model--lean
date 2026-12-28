module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Weak

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Extend the weak primary identities to all finite combinations. Along
the logarithmic radius the dilation identity is a scalar differential
equation. This makes a weak primary an eigenvector of each radial dilation. -/

open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d t : ℝ} {q : Fin 3 → Space G Δ}

private theorem lin_test (f : Word → Space G Δ) {x y : Space G Δ}
    (h : ∀ a, ⟪x,f a⟫_ℝ = ⟪y,vector G Δ a⟫_ℝ) (p : Raw) :
    ⟪x,lin f p⟫_ℝ = ⟪y,lift G Δ p⟫_ℝ := by
  rw [← lin_vector,lin_combine,lin_combine]
  simp only [combine,inner_sum,real_inner_smul_right,h]

theorem weak_D (h : WeakVector G Δ d q) (a : Fin 3) (p : Raw) :
    ⟪q a,D₀ G Δ p⟫_ℝ = d * ⟪q a,lift G Δ p⟫_ℝ := by
  rw [← real_inner_smul_left]
  refine lin_test (Word.D G Δ) (fun x => ?_) p
  rw [vector_eq_state, real_inner_smul_left]
  exact h.dilation _ x.label _ x.good a

theorem weak_P (h : WeakVector G Δ d q) (a i : Fin 3) (p : Raw) :
    ⟪q a,P₀ G Δ i p⟫_ℝ = 0 := by
  have he (x : Word) : ⟪q a,Word.P G Δ i x⟫_ℝ = ⟪(0:Space G Δ),vector G Δ x⟫_ℝ :=
    (h.primary _ x.label _ x.good a i).trans (inner_zero_left _).symm

  exact (lin_test _ he p).trans (inner_zero_left _)

def spinAction (q : Fin 3 → Space G Δ) (a i j : Fin 3) : Space G Δ :=
  (if a = i then q j else 0) - (if a = j then q i else 0)

theorem weak_M (h : WeakVector G Δ d q) (a i j : Fin 3) (p : Raw) :
    ⟪q a,M₀ G Δ i j p⟫_ℝ = ⟪spinAction q a i j,lift G Δ p⟫_ℝ := by
  refine lin_test (Word.M G Δ i j) (fun x => ?_) p
  rw [vector_eq_state]
  exact h.rotation _ x.label _ x.good a i j

private theorem exponential {f : ℝ → ℝ} (h : ∀ s, s ≤ 0 → HasDerivAt f (d * f s) s)
    {u : ℝ} (hu : u ≤ 0) : f u = Real.exp (d * u) * f 0 := by
  let g := fun s => Real.exp (-(d*s)) * f s
  have hd (s) (hs : s ≤ 0) : HasDerivAt g 0 s := by
    have he := ((((hasDerivAt_id' s).const_mul d).neg).exp).fun_mul (h s hs)
    convert he using 1
    ring
  have hc : ContinuousOn g (Set.Icc u 0) :=
    fun s hs => (hd s hs.2).continuousAt.continuousWithinAt
  have hz := constant_of_has_deriv_right_zero hc
    (fun s hs => (hd s hs.2.le).hasDerivWithinAt) 0 (Set.right_mem_Icc.mpr hu)
  simp only [g,mul_zero,Real.exp_zero,inv_one,one_mul,Real.exp_neg] at hz
  rw [hz,mul_inv_cancel_left₀ (Real.exp_pos _).ne']

theorem weak_orbit (h : WeakVector G Δ d q) (hc : G.IsConformal (fun _ => Δ))
    (ht : UnitRadius t) (a : Fin 3) (p : Raw) :
    ⟪q a, S G Δ t p⟫_ℝ = Real.exp (d * Real.log t) * ⟪q a, lift G Δ p⟫_ℝ := by
  let f := fun s => ⟪q a, S G Δ (Real.exp s) p⟫_ℝ
  have hd (s) (hs : s ≤ 0) : HasDerivAt f (d * f s) s := by
    have hv : UnitRadius (Real.exp s) := ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hs⟩
    have he := (S_deriv hc hv p).scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (by simp)
    rw [one_smul] at he
    have hz := (hasDerivAt_const s (q a)).inner ℝ he
    rw [inner_zero_left,add_zero,show lin (Word.D G Δ) = D₀ G Δ from rfl,
      weak_D h, lift_shrink] at hz
    refine hz.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    dsimp only [f,Function.comp_apply]
    rw [← Real.exp_add,sub_add_cancel]
  simpa only [f,Real.exp_log ht.1,Real.exp_zero,S_one] using
    exponential hd (Real.log_nonpos ht.1.le ht.2)

theorem weak_eigen (h : WeakVector G Δ d q) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (ht : UnitRadius t) (a : Fin 3) :
    extend (S G Δ t) (q a) = Real.exp (d * Real.log t) • q a := by
  apply inner_lift_ext
  intro p
  rw [real_inner_smul_left,← weak_orbit h hc ht]

  refine (dense_lift G Δ).induction_on
    (p := fun x => ⟪extend (S G Δ t) x, lift G Δ p⟫_ℝ = ⟪x,S G Δ t p⟫_ℝ)
    (q a) (isClosed_eq (by fun_prop) (by fun_prop)) (fun y => ?_)
  rw [(S_controlled hc hb ht).eq]
  exact S_symm hc ht y p

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
