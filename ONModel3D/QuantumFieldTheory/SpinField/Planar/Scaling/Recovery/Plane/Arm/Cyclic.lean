module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Cyclic.Orbit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint approximation by cyclic subspaces forces an abelian von Neumann algebra
to equal its commutant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Cyclic

open ContinuousLinearMap
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Approximates (D : VonNeumannAlgebra H) : Prop :=
  ∀ x y z : H, ∀ ε > (0 : ℝ), ∃ e x' y' z' : H,
    x' ∈ space D e ∧ y' ∈ space D e ∧ z' ∈ space D e ∧
    ‖x-x'‖ < ε ∧ ‖y-y'‖ < ε ∧ ‖z-z'‖ < ε

private theorem projection_le (K : ClosedSubmodule ℂ H) {x y : H} (hy : y ∈ K) :
    ‖x-K.toSubmodule.starProjection x‖ ≤ ‖x-y‖ := by
  simp only [← dist_eq_norm,Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem hy

private theorem sandwich_error (K : ClosedSubmodule ℂ H) (T : H →L[ℂ] H) (x : H) :
    let Q := K.toSubmodule.starProjection
    ‖T x-Q (T (Q x))‖ ≤ ‖T x-Q (T x)‖ + ‖T‖ * ‖x-Q x‖ := by
  intro Q
  have he : T x-Q (T (Q x)) = (T x-Q (T x)) + Q (T (x-Q x)) := by
    rw [map_sub,map_sub]
    abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add le_rfl
    ((K.toSubmodule.norm_starProjection_apply_le _).trans (T.le_opNorm _)))

theorem commute_selfAdjoint (D : VonNeumannAlgebra H) (hD : D ≤ D.commutant) (h : Approximates D)
    {S T : H →L[ℂ] H} (hS : S ∈ D.commutant) (hT : T ∈ D.commutant)
    (hSa : IsSelfAdjoint S) (hTa : IsSelfAdjoint T) : Commute S T := by
  have hdiag (x : H) : (⟪S x,T x⟫_ℂ).im = 0 := by
    let realPairs : Set (H × H) := {p | (⟪p.1,p.2⟫_ℂ).im = 0}
    have hclosed : IsClosed realPairs := isClosed_eq (by fun_prop) continuous_const
    suffices hh : (S x,T x) ∈ closure realPairs by
      rw [hclosed.closure_eq] at hh
      exact hh
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let C := ‖S‖ + ‖T‖ + 1
    have hC : 0 < C := by unfold C; linarith [norm_nonneg S,norm_nonneg T]
    let δ := ε/C
    have hδ : 0 < δ := div_pos hε hC
    obtain ⟨e,x',y',z',hx,hy,hz,hx',hy',hz'⟩ := h x (S x) (T x) δ hδ
    let K := space D e
    let Q := K.toSubmodule.starProjection
    have hQ : Q ∈ D.commutant := by
      have heq : UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support.projection D.commutant e = Q :=
        congrArg (fun A : VonNeumannAlgebra H => (space A e).toSubmodule.starProjection)
          D.commutant_commutant
      exact heq ▸ UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Support.projection_mem D.commutant e
    have hQa : IsSelfAdjoint Q := isSelfAdjoint_starProjection _
    have hQQ : Q (Q x) = Q x := Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem _ _)
    let Sq := Q*S*Q
    let Tq := Q*T*Q
    have hSq : Sq ∈ D.commutant := mul_mem (mul_mem hQ hS) hQ
    have hTq : Tq ∈ D.commutant := mul_mem (mul_mem hQ hT) hQ
    have hSqa : IsSelfAdjoint Sq := by
      simp only [Sq,isSelfAdjoint_iff,star_mul,hQa.star_eq,hSa.star_eq,mul_assoc]
    have hTqa : IsSelfAdjoint Tq := by
      simp only [Tq,isSelfAdjoint_iff,star_mul,hQa.star_eq,hTa.star_eq,mul_assoc]
    have him := diagonal D hD hSq hTq hSqa hTqa
      (e := e) (x := Q x) (Submodule.starProjection_apply_mem _ _)
      (Submodule.starProjection_apply_mem _ _)
    have hreal : (Q (S (Q x)),Q (T (Q x))) ∈ realPairs := by
      change (⟪Q (S (Q x)),Q (T (Q x))⟫_ℂ).im = 0
      simpa only [Sq,Tq,mul_apply_eq_comp,hQQ] using him
    have hxerr := (projection_le K hx).trans_lt hx'
    have hyerr := (projection_le K hy).trans_lt hy'
    have hzerr := (projection_le K hz).trans_lt hz'
    have hclose (A : H →L[ℂ] H) (hA : ‖A‖+1 ≤ C) (herr : ‖A x-Q (A x)‖ < δ) :
        ‖A x-Q (A (Q x))‖ < ε := by
      refine (sandwich_error K A x).trans_lt
        ((add_lt_add_of_lt_of_le herr (mul_le_mul_of_nonneg_left hxerr.le (norm_nonneg _))).trans_le ?_)
      calc
        δ + ‖A‖*δ = (‖A‖+1)*δ := by ring
        _ ≤ C*δ := mul_le_mul_of_nonneg_right hA hδ.le
        _ = ε := by dsimp [δ]; rw [mul_div_cancel₀ _ hC.ne']
    have hSC : ‖S‖+1 ≤ C := by dsimp [C]; linarith [norm_nonneg T]
    have hTC : ‖T‖+1 ≤ C := by dsimp [C]; linarith [norm_nonneg S]
    refine ⟨_,hreal,?_⟩
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt (hclose S hSC hyerr) (hclose T hTC hzerr)
  have hsym : IsSelfAdjoint (T*S) := isSelfAdjoint_iff_isSymmetric.mpr <|
    (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr fun x => by
      apply RCLike.conj_eq_iff_im.mpr
      change (⟪T (S x),x⟫_ℂ).im = 0
      have he : ⟪T (S x),x⟫_ℂ = ⟪S x,T x⟫_ℂ := hTa.isSymmetric (S x) x
      exact (congrArg Complex.im he).trans (hdiag x)
  have he := hsym.star_eq
  rwa [star_mul,hSa.star_eq,hTa.star_eq] at he

private theorem parts_mem (D : VonNeumannAlgebra H) {A : H →L[ℂ] H} (hA : A ∈ D) :
    (realPart A : H →L[ℂ] H) ∈ D ∧ (imaginaryPart A : H →L[ℂ] H) ∈ D := by
  constructor
  · rw [realPart_apply_coe, ← Complex.coe_smul]
    exact D.toStarSubalgebra.smul_mem (add_mem hA (star_mem hA)) _
  · rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact D.toStarSubalgebra.smul_mem (D.toStarSubalgebra.smul_mem (sub_mem hA (star_mem hA)) _) _

theorem commutant_eq (D : VonNeumannAlgebra H) (hD : D ≤ D.commutant) (h : Approximates D) :
    D.commutant = D := by
  have hall {S T : H →L[ℂ] H} (hS : S ∈ D.commutant) (hT : T ∈ D.commutant)
      (hTa : IsSelfAdjoint T) : Commute S T := by
    obtain ⟨hr,hi⟩ := parts_mem D.commutant hS
    have hrc := commute_selfAdjoint D hD h hr hT (realPart S).property hTa
    have hic := commute_selfAdjoint D hD h hi hT (imaginaryPart S).property hTa
    rw [← realPart_add_I_smul_imaginaryPart S]
    exact hrc.add_left (hic.smul_left Complex.I)
  refine le_antisymm ?_ hD
  intro T hT
  rw [← D.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro S hS
  obtain ⟨hr,hi⟩ := parts_mem D.commutant hT
  have hrc := hall hS hr (realPart T).property
  have hic := hall hS hi (imaginaryPart T).property
  rw [← realPart_add_I_smul_imaginaryPart T]
  exact (hrc.add_right (hic.smul_right Complex.I)).eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Cyclic
end
