module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Equality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Physical pulses move a local word across a phase-weighted future insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Vacuum (moment pairing reverseAdjoint reverseAdjoint_reverseAdjoint)
open Margin (wedgeCoordinates)
open Projection (Inside Pulses leg)
open Projection.Inversion (future region)
open UniqueCFT.Modular (Cyclic localSpace localSpace_commutant realOrbit)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)} {d : ℂ}

theorem exchange_of_pulses (hΩ : G.vacuum = A.vacuum.val)
    (hP : ∀ U : Region, IsOpen U → Pulses A (G.net.alg U) (wedgeCoordinates ⁻¹' U))
    (hr : A.IsRegular) (ha : A.adjoint 0 = 0) (hw : A.Represents W)
    (hf : ∀ f : RealTest, Inside future f →
      d • leg A 0 f ∈ (Vacuum.network G (wedgeCoordinates '' past 1)).symplComp) :
    ∀ w, JointField.IsLocalWord region w → ∀ f : RealTest, Inside future f →
      d * moment W (w ++ [(0,JointField.complexify f)]) =
        conj d * moment W ((0,JointField.complexify f)::w) := by
  let O := wedgeCoordinates '' past 1
  let M := G.net.alg O
  have ho : IsOpen O := wedgeCoordinates.toHomeomorph.isOpenMap _ (past_open 1)
  have hcyc : Cyclic M A.vacuum.val := by
    rw [← hΩ]
    exact G.cyclic O ho ((past_nonempty 1).image _)
  have had (i : Fin 2) : A.adjoint i = i := by
    fin_cases i
    · exact ha
    · change A.adjoint (1 : Fin 2) = 1
      by_contra hn
      have hz : A.adjoint 1 = 0 := by omega
      exact (by decide : (1 : Fin 2) ≠ 0) (hr.involutive.injective (hz.trans ha.symm))
  have hsub : region ⊆ wedgeCoordinates ⁻¹' O := by
    intro y hy
    refine ⟨y,?_,rfl⟩
    change |y 0| + ‖Projection.Inversion.plane y‖ < 1 at hy
    change ‖Projection.Inversion.plane y‖ < 1-y 0
    linarith only [hy,le_abs_self (y 0)]
  intro w hwloc f hf'
  have hloc : JointField.IsLocalWord (wedgeCoordinates ⁻¹' O) w :=
    fun a ha' => ⟨(hwloc a ha').1,(hwloc a ha').2.trans hsub⟩
  have hz := hf f hf'
  change d • leg A 0 f ∈ (localSpace M G.vacuum).symplComp at hz
  rw [hΩ,← localSpace_commutant hcyc] at hz
  let S := {u : E | ⟪u,A.vector w⟫_ℂ = ⟪A.vector (A.starWord w),u⟫_ℂ}
  have hS : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) (continuous_const.inner continuous_id)
  have hrooms : (realOrbit M.commutant A.vacuum.val : Set E) ⊆ S := by
    rintro _ ⟨B,hB,hself,rfl⟩
    have he := (hP O ho).move_word had hB hloc A.vacuum A.vacuum
    change ⟪B A.vacuum.val,A.vector w⟫_ℂ = ⟪B (A.vector (A.starWord w)),A.vacuum.val⟫_ℂ at he
    exact he.trans ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself).apply_clm _ _)
  have he := closure_minimal hrooms hS
    (show d • leg A 0 f ∈ closure (realOrbit M.commutant A.vacuum.val : Set E) from hz)
  change ⟪d • leg A 0 f,A.vector w⟫_ℂ = ⟪A.vector (A.starWord w),d • leg A 0 f⟫_ℂ at he
  let a : JointField.Letter 2 (Fin 2) := (0,JointField.complexify f)
  have hf₀ : leg A 0 f = A.vector [a] := by
    simp only [leg,Projection.field,JointField.vector,JointField.word,List.map_singleton,List.prod_singleton,a]
  have hconj : JointField.conjugate (JointField.complexify f) = JointField.complexify f :=
    SchwartzMap.ext fun x => Complex.conj_ofReal (f x)
  have hstar : A.starWord w = reverseAdjoint w := by
    simp only [JointField.starWord,reverseAdjoint,had]
    rfl
  have ha₀ : reverseAdjoint [a] = [a] := by
    simp only [a,reverseAdjoint,List.reverse_singleton,List.map_singleton,Critical.Vacuum.adjointLetter,hconj]
  rw [inner_smul_left,inner_smul_right,hf₀,hstar,← Projection.Reeh.pairing_vector hr had hw,
    ← Projection.Reeh.pairing_vector hr had hw,pairing,pairing,ha₀,reverseAdjoint_reverseAdjoint] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
