module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Hilbert
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! For a local unitary, a single layer contraction reproduces its action
on any finite list of vectors. A linear bound for unitaries then extends to
the whole local algebra with a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Loop.Time.Light.Recover
open scoped Matrix.Norms.L2Operator
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : H →L[ℂ] H}

private theorem lift_bound {V : Ultrafilter Index} {E : Index → Type*}
    [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℂ (E p)]
    (c : Wave.Chart V E Wave.Layer) {X : operators E} (hX : ∀ i, ‖X.val i‖ ≤ 1) (i : Index) :
    ‖(c.lift X).val i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  exact (c.row_le i _).trans (((X.val i).le_of_opNorm_le (hX i) _).trans
    (mul_le_mul_of_nonneg_left (c.reverse.row_le i x) zero_le_one))

/-- A contraction on the patch agrees with the local unitary on finitely many vectors. -/
theorem unitary_lift {U : Ultrafilter ℕ} {V : Ultrafilter Index} {P : Patch}
    {J : H →ₗᵢ[ℂ] Space V Wave.Layer} (hV : (V : Filter Index) ≤ mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V J P M)
    (hA : A ∈ M) (hu : A ∈ unitary (H →L[ℂ] H)) (s : Finset H) :
    ∃ X : operators Wave.Layer, Wave.On V P X ∧ (∀ p, ‖X.val p‖ ≤ 1) ∧
      ∀ x ∈ s, pullback J (operator V X) x = A x := by
  classical
  let Q : Patch := fun _ _ => ∅
  have hd := digits_atTop hV
  have hf : ∀ᶠ p : Index in V, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1 := by
    filter_upwards [hP,tendsto_atTop.mp hd 1] with p hp hk
    simp only [Q,Finset.union_empty]
    intro j hj
    have hm : (j,0) ∈ P.bits p :=
      Finset.mem_product.mpr ⟨hj,Finset.mem_range.mpr (Nat.succ_le_iff.mp hk)⟩
    exact (Finset.mem_product.mp (hp hm)).1
  let c := Wave.coords P Q hf
  let d := westChart V P.space (P.remove Q).space (P.extra Q)
  let J' := view d (view c J)
  have h := (hl.west hf).transport d (fun i => Wave.rows ((P.remove Q).space i × P.extra Q i))
    (.of_forall fun i _ => westChart_rows V P.space (P.remove Q).space (P.extra Q) i)
  obtain ⟨X,hX,hm⟩ := synchronize V hd (fun j : s => J' j.val) (fun j => J' (A j.val))
    (fun j k Z hz => exterior_invariant J' (h (columnSeq P.space Z hz)
      (.of_forall fun i B => columns_commute (Z i) B)) hA hu j.val k.val)
  let Y := Wave.westSeq (P.remove Q).space (P.extra Q) X hX
  refine ⟨c.lift Y,Wave.on_west P Q hf X hX,lift_bound c (X := Y)
    (fun i => (Wave.norm_west_le _).trans (hX i)),fun x hx => ?_⟩
  have hY : d.lift (rowSeq (fun i => (P.remove Q).space i × P.extra Q i) X hX) = Y :=
    west_lift V (P.remove Q).space (P.extra Q) X hX
  rw [← pullback_lift,← hY,← pullback_lift]
  refine ext_inner_left ℂ fun z => ?_
  rw [pullback_inner]
  have hm' := (hm ⟨x,hx⟩).1
  dsimp only at hm'
  rw [hm']
  exact J'.inner_map_map _ _

/-- A linear estimate on the unitary elements gives a norm estimate on the algebra. -/
theorem unitary_bound (F : (H →L[ℂ] H) →ₗ[ℂ] H) {C : ℝ}
    (h : ∀ B ∈ M, B ∈ unitary (H →L[ℂ] H) → ‖F B‖ ≤ C) (hA : A ∈ M) :
    ‖F A‖ ≤ 2*C*‖A‖ := by
  have hclosed : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra,← M.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let alg := StarSubalgebra.cstarAlgebra M.toStarSubalgebra (h_closed := hclosed)
  let X : M.toStarSubalgebra := ⟨A,hA⟩
  obtain ⟨u,z,he,hz⟩ := @CStarAlgebra.exists_sum_four_unitary (↥M.toStarSubalgebra) alg X
  let f := F.comp M.toStarSubalgebra.subtype.toLinearMap
  change ‖f X‖ ≤ 2*C*‖A‖
  rw [he,map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : Fin 4) : ‖f (z i • (u i).val)‖ ≤ ‖A‖/2*C := by
    rw [map_smul,norm_smul]
    exact mul_le_mul (hz i) (h _ (u i).val.property
      (Unitary.map_mem M.toStarSubalgebra.subtype (u i).property)) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun i _ => hb i).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
