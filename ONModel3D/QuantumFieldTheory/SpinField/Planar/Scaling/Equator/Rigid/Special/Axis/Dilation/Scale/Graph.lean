module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Scale.Series
public import UniqueCFT.Conformal.Modular.Generation
import Mathlib.Tactic.Linarith

/-! A short dilation maps the closed graph of a double cone to the closed
graph of a larger one. A graph pair which is implemented by an operator of
an algebra with separating vacuum belongs to the smaller algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open Complex Filter Set
open scoped Topology ComplexConjugate Nat InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ r : ℝ} {x y Ω : E}
    {M N : VonNeumannAlgebra E}

/-- The graph of a subalgebra decides membership. No bound on the approximants is needed. -/
theorem Pair.algebra (hn : N ≤ M) (hc : Cyclic M.commutant Ω) {Z : E →L[ℂ] E} (hZ : Z ∈ M)
    (hg : (Z Ω, star Z Ω) ∈ Pair.graph N Ω) : Z ∈ N := by
  rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro Y hY
  have hcomm {A C : E →L[ℂ] E} (hA : A ∈ M) (hC : C ∈ M.commutant) (v : E) :
      A (C v) = C (A v) :=
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hC A hA) v
  have key (C : E →L[ℂ] E) (hC : C ∈ M.commutant) (B : E →L[ℂ] E) (hB : B ∈ M.commutant) :
      ⟪C (star Z Ω), Y (B Ω)⟫_ℂ = ⟪C Ω, Y (B (Z Ω))⟫_ℂ := by
    refine closure_minimal (s := vacuumPairs N Ω)
      (t := {p : E × E | ⟪C p.2, Y (B Ω)⟫_ℂ = ⟪C Ω, Y (B p.1)⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) hg
    rintro _ ⟨A,hA,rfl⟩
    change ⟪C (star A Ω), Y (B Ω)⟫_ℂ = ⟪C Ω, Y (B (A Ω))⟫_ℂ
    rw [← hcomm (star_mem (hn hA)) hC, ← hcomm (hn hA) hB, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    congr 1
    exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hY A hA) (B Ω)
  refine ContinuousLinearMap.ext fun w => ?_
  have hd : {w | (Z * Y) w = (Y * Z) w} = univ := by
    refine (isClosed_eq (Z*Y).continuous (Y*Z).continuous).closure_eq.symm.trans
      (Dense.closure_eq (hc.mono ?_))
    rintro _ ⟨B,rfl⟩
    refine hc.eq_of_inner_left ℂ fun C => ?_
    have hk : ⟪C.val Ω, Z (Y (B.val Ω))⟫_ℂ = ⟪C.val Ω, Y (Z (B.val Ω))⟫_ℂ := by
      rw [hcomm hZ B.property, ← key C.val C.property B.val B.property,
        ← hcomm (star_mem hZ) C.property, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have hj := congrArg conj hk
    rwa [inner_conj_symm, inner_conj_symm] at hj
  exact (show w ∈ {w | (Z * Y) w = (Y * Z) w} from hd ▸ mem_univ w).symm

namespace Speed

variable (h : Speed G T) (S : Space G T R)

include h S

theorem local_move (hρ : 0 < ρ) (hl : Local G T ρ x y) (hr : |r| ≤ 1/1000) :
    (motion (standard h.future.1 h.future.2) r x, motion (standard h.future.1 h.future.2) r y) ∈
      Pair.graph (G.net.alg (core (3*ρ))) G.vacuum := by
  have hM := h.core_standard (show 0 < 3*ρ by linarith)
  refine (Pair.graph_iff hM.1 hM.2).mpr (graph_of_local_pair hM.1 hM.2 fun B hB hs => ?_)
  rw [h.weak_series S hρ hl hB hr, ← inner_conj_symm, h.weak_series S hρ hl.swap hB hr,
    Complex.conj_tsum]
  refine tsum_congr fun m => ?_
  rw [map_mul, conj_ofReal, inner_conj_symm]
  have hw := Pair.weak (Pair.mono (G.net.mono (core_mono (by linarith : 2*ρ ≤ 3*ρ)))
    (h.iterate_local S hρ (by linarith : ρ < 2*ρ) hl m).graph) hB
  rw [hs.star_eq] at hw
  rw [hw]

/-- A short dilation enlarges the double cone at most by a fixed factor. -/
theorem graph_move (hρ : 0 < ρ) (hg : (x,y) ∈ Pair.graph (G.net.alg (core ρ)) G.vacuum)
    (hr : |r| ≤ 1/1000) :
    (motion (standard h.future.1 h.future.2) r x, motion (standard h.future.1 h.future.2) r y) ∈
      Pair.graph (G.net.alg (core (4*ρ))) G.vacuum := by
  obtain ⟨u,v,hl,hu,hv,-⟩ := h.exists_window S hρ (by linarith : ρ < 4/3*ρ) hg
  refine isClosed_closure.mem_of_tendsto
    ((((motion _ r).continuous.tendsto x).comp hu).prodMk_nhds
      (((motion _ r).continuous.tendsto y).comp hv)) (.of_forall fun n => ?_)
  have hm := h.local_move S (by linarith : 0 < 4/3*ρ) (hl n) hr
  rwa [show 3*(4/3*ρ) = 4*ρ by ring] at hm

end Speed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
