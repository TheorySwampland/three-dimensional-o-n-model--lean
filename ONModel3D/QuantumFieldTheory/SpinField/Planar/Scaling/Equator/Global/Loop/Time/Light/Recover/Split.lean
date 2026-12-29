module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Conjugate

/-! # Local coordinate charts for the two matrix actions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

private theorem action_reindex {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (M : Matrix A A ℂ) (N : Matrix B B ℂ)
    (h : ∀ a b, N (e a) (e b) = M a b) (x : EuclideanSpace ℂ A) :
    toEuclideanCLM (𝕜 := ℂ) (n := B) N (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e x) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (toEuclideanCLM (𝕜 := ℂ) (n := A) M x) := by
  ext j
  obtain ⟨a,rfl⟩ := e.surjective j
  change (∑ b, N (e a) b * x (e.symm b)) = ∑ b, M (e.symm (e a)) b * x b
  rw [e.symm_apply_apply]
  symm
  refine Fintype.sum_equiv e _ _ fun b => ?_
  rw [e.symm_apply_apply,h]

variable {ι : Type*} (U : Ultrafilter ι) (I J K : ι → Type*)
  [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (K i)]

/-- Put the first matrix coordinate in the active slot. -/
def westChart : Wave.Chart U (fun i => Wave.Space (I i) (J i × K i)) (Wave.Family I J K) :=
  ⟨fun _ => True,.of_forall fun _ => trivial,fun i _ =>
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodAssoc (I i) (J i) (K i)).symm⟩

/-- Put the second matrix coordinate in the active slot. -/
def eastChart : Wave.Chart U (fun i => Wave.Space (J i) (I i × K i)) (Wave.Family I J K) :=
  ⟨fun _ => True,.of_forall fun _ => trivial,fun i _ =>
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ ((Equiv.prodAssoc (J i) (I i) (K i)).symm.trans
      ((Equiv.prodComm (J i) (I i)).prodCongr (Equiv.refl (K i))))⟩

theorem westChart_rows (i : ι) (X : Matrix (I i) (I i) ℂ) (x : Wave.Space (I i) (J i × K i)) :
    Wave.west (J i) (K i) X ((westChart U I J K).iso i trivial x) =
      (westChart U I J K).iso i trivial (Wave.rows (J i × K i) X x) := by
  unfold Wave.west Wave.rows
  apply action_reindex
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩
  change ((X ⊗ₖ (1 : Matrix (J i) (J i) ℂ)) ⊗ₖ (1 : Matrix (K i) (K i) ℂ)) ((a,b),c) ((a',b'),c') =
    (X ⊗ₖ (1 : Matrix (J i × K i) (J i × K i) ℂ)) (a,b,c) (a',b',c')
  simp only [kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [hb,hc]

theorem eastChart_rows (i : ι) (Y : Matrix (J i) (J i) ℂ) (x : Wave.Space (J i) (I i × K i)) :
    Wave.east (I i) (K i) Y ((eastChart U I J K).iso i trivial x) =
      (eastChart U I J K).iso i trivial (Wave.rows (I i × K i) Y x) := by
  unfold Wave.east Wave.rows
  apply action_reindex
  rintro ⟨b,a,c⟩ ⟨b',a',c'⟩
  change (((1 : Matrix (I i) (I i) ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix (K i) (K i) ℂ)) ((a,b),c) ((a',b'),c') =
    (Y ⊗ₖ (1 : Matrix (I i × K i) (I i × K i) ℂ)) (b,a,c) (b',a',c')
  simp only [kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [ha,hc]

variable {I} in
theorem west_lift (X : ∀ i, Matrix (I i) (I i) ℂ) {C : ℝ} (hX : ∀ i, ‖X i‖ ≤ C) :
    (westChart U I J K).lift (rowSeq (fun i => J i × K i) X hX) = Wave.westSeq J K X hX := by
  apply Subtype.ext
  funext i
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := ((westChart U I J K).iso i trivial).surjective y
  rw [Wave.Chart.lift_apply _ _ trivial]
  exact (westChart_rows U I J K i (X i) x).symm

variable {J} in
theorem east_lift (Y : ∀ i, Matrix (J i) (J i) ℂ) {C : ℝ} (hY : ∀ i, ‖Y i‖ ≤ C) :
    (eastChart U I J K).lift (rowSeq (fun i => I i × K i) Y hY) = Wave.eastSeq I K Y hY := by
  apply Subtype.ext
  funext i
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := ((eastChart U I J K).iso i trivial).surjective y
  rw [Wave.Chart.lift_apply _ _ trivial]
  exact (eastChart_rows U I J K i (Y i) x).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
