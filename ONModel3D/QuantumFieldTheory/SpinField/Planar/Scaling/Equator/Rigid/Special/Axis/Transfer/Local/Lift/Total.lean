module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wightman
public import UniqueCFT.Field.Spectrum.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Joint
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! The shrinking product letters generate a total polynomial
family in the original two-component Wightman Hilbert space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical.Vacuum Filter QFTInfra.Foundation QFTInfra.WightmanAxiom Submodule
open Probe (Letter)
open UniqueCFT.GNS.Spectrum.Wick (Total)
open scoped InnerProductSpace

private theorem letter_linear_zero (i : Fin 2) (L : Window 2 →L[ℂ] ℂ)
    (hL : ∀ n p, L (⟨i,n,p⟩ : Letter).entry.2 = 0) (f : Window 2) : L f = 0 :=
  SchwartzMap.dense_hasCompactSupport.induction
    (P := fun g : Window 2 => L g = 0)
    (fun _ hg => Letter.dense_of_eventually i hg L
      (Eventually.of_forall fun n x _ => hL n (Reading.event x)))
    (isClosed_eq L.continuous continuous_const) f

private theorem letter_multilinear_zero {n : ℕ} (l : Fin n → Fin 2)
    (P : ContinuousMultilinearMap ℂ (fun _ : Fin n => Window 2) ℂ)
    (h : ∀ b : Fin n → Letter, (∀ i, (b i).color = l i) → P (fun i => (b i).entry.2) = 0)
    (f : Fin n → Window 2) : P f = 0 := by
  have hs (s : Finset (Fin n)) : ∀ g : Fin n → Window 2,
      (∀ i ∉ s, ∃ b : Letter, b.color = l i ∧ g i = b.entry.2) → P g = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      choose b hb he using fun i => hg i (Finset.notMem_empty i)
      rw [show g = (fun i => (b i).entry.2) from funext he]
      exact h b hb
    | @insert i s hi ih =>
      intro g hg
      let L := P.toContinuousLinearMap g i
      have hz : L (g i) = 0 := by
        refine letter_linear_zero (l i) L (fun k p => ?_) _
        let b : Letter := ⟨l i,k,p⟩
        change P (Function.update g i b.entry.2) = 0
        apply ih
        intro j hj
        by_cases he : j = i
        · subst j
          exact ⟨b,rfl,Function.update_self i _ _⟩
        · rw [Function.update_of_ne he]
          exact hg j (by simp [he,hj])
      change P (Function.update g i (g i)) = 0 at hz
      rwa [Function.update_eq_self] at hz
  exact hs Finset.univ f (by simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

theorem letter_total (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (_hW : IsWightmanMultiplet W) :
    Total (fun w : List Letter => A.vector (w.map Letter.entry)) := by
  let L := Submodule.span ℂ (Set.range fun w : List Letter => A.vector (w.map Letter.entry))
  let V := L.topologicalClosure
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change V = ⊤
  apply orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  have hword (w : Word 2 (Fin 2)) : ⟪x,A.vector w⟫_ℂ = 0 := by
    obtain ⟨J,hJ,_⟩ := Projection.Reeh.joint (labels w) hr had hw
    let P := ((innerSL ℂ x).comp J).compContinuousMultilinearMap
      (SchwartzMap.productTensorMLM (E := Point 2) w.length)
    have hp (b : Fin w.length → Letter) (hb : ∀ i, (b i).color = labels w i) :
        P (fun i => (b i).entry.2) = 0 := by
      change ⟪x,J (SchwartzMap.productTensor (fun i => (b i).entry.2))⟫_ℂ = 0
      rw [hJ]
      have he : make (labels w) (fun i => (b i).entry.2) = (List.ofFn b).map Letter.entry := by
        rw [make, List.map_ofFn]
        congr 1
        funext i
        exact Prod.ext (hb i).symm rfl
      change ⟪x,A.vector (make (labels w) (fun i => (b i).entry.2))⟫_ℂ = 0
      rw [he]
      exact (Submodule.mem_orthogonal' _ _).mp hx _
        (L.le_topologicalClosure (Submodule.subset_span ⟨List.ofFn b,rfl⟩))
    have hz := letter_multilinear_zero (labels w) P hp (tests w)
    change ⟪x,J (SchwartzMap.productTensor (tests w))⟫_ℂ = 0 at hz
    rw [hJ] at hz
    change ⟪x,A.vector (make (labels w) (tests w))⟫_ℂ = 0 at hz
    rwa [make_labels_tests] at hz
  have hzero (y : E) : ⟪x,y⟫_ℂ = 0 :=
    (show Total A.vector from hr.cyclic).induction
      (P := fun y => ⟪x,y⟫_ℂ = 0)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      hword (inner_zero_right _)
      (fun _ _ ha hb => by rw [inner_add_right,ha,hb,zero_add])
      (fun _ _ ha => by rw [inner_smul_right,ha,mul_zero]) y
  rw [Submodule.mem_bot]
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (hzero x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
