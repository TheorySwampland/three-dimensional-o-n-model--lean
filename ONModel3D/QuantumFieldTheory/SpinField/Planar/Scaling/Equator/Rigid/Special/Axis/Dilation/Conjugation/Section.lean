module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Dynamics
public import UniqueCFT.Entropy.WordConjugation
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Basic

/-! Conjugations of the rows of a bounded sequence pass to the limit space.
A family of holomorphic groups that is reversed by the conjugations is also
reversed in the limit, and the space of heated vectors is preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality

open Equator.Loop.Time.Light.Ultra Filter
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology InnerProductSpace ComplexConjugate

section Restrict

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Restriction to an invariant subspace. -/
def restrict (J : Conjugation H) (K : Submodule ℂ H) (h : ∀ x ∈ K, J.act x ∈ K) :
    Conjugation K where
  act := {
    toFun x := ⟨J.act x.val, h _ x.property⟩
    invFun x := ⟨J.act x.val, h _ x.property⟩
    left_inv x := Subtype.ext (J.twice x.val)
    right_inv x := Subtype.ext (J.twice x.val)
    map_add' x y := Subtype.ext (map_add J.act x.val y.val)
    map_smul' z x := Subtype.ext (J.act.map_smulₛₗ z x.val)
    norm_map' x := J.act.norm_map x.val }
  twice x := Subtype.ext (J.twice x.val)
  inner_eq x y := J.inner_eq x.val y.val

theorem restrict_val (J : Conjugation H) (K : Submodule ℂ H) (h : ∀ x ∈ K, J.act x ∈ K) (x : K) :
    ((restrict J K h).act x).val = J.act x.val := rfl

/-- The vectors carried into a closed subspace by a conjugation. -/
def pull (J : Conjugation H) (K : Submodule ℂ H) : Submodule ℂ H where
  carrier := {x | J.act x ∈ K}
  zero_mem' := by
    change J.act 0 ∈ K
    rw [map_zero]
    exact K.zero_mem
  add_mem' := by
    intro x y hx hy
    change J.act (x + y) ∈ K
    rw [map_add]
    exact K.add_mem hx hy
  smul_mem' := by
    intro z x hx
    change J.act (z • x) ∈ K
    rw [map_smulₛₗ]
    exact K.smul_mem _ hx

theorem pull_closed (J : Conjugation H) {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) :
    IsClosed (pull J K : Set H) := hK.preimage J.act.continuous

/-- A conjugation commutes with the projection onto an invariant subspace. -/
theorem project (J : Conjugation H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (h : ∀ x ∈ K, J.act x ∈ K) (x : H) : J.act (K.starProjection x) = K.starProjection (J.act x) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h _ (K.starProjection_apply_mem x)) fun y hy => ?_).symm
  rw [← map_sub, ← J.twice y, J.inner_eq, ← inner_conj_symm,
    Submodule.starProjection_inner_eq_zero x _ (h y hy), map_zero]

end Restrict

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (c : ∀ i, Conjugation (E i)) (U : Ultrafilter ι)

/-- Row by row conjugation. -/
def rows : sections E ≃ₛₗ[starRingEnd ℂ] sections E where
  toFun x := ⟨fun i => (c i).act (x.val i), by
    obtain ⟨C,hC⟩ := x.property
    exact ⟨C, fun i => ((c i).act.norm_map _).trans_le (hC i)⟩⟩
  invFun x := ⟨fun i => (c i).act (x.val i), by
    obtain ⟨C,hC⟩ := x.property
    exact ⟨C, fun i => ((c i).act.norm_map _).trans_le (hC i)⟩⟩
  left_inv x := Subtype.ext (funext fun i => (c i).twice _)
  right_inv x := Subtype.ext (funext fun i => (c i).twice _)
  map_add' x y := Subtype.ext (funext fun i => map_add (c i).act _ _)
  map_smul' z x := Subtype.ext (funext fun i => (c i).act.map_smulₛₗ z _)

theorem rows_apply (x : sections E) (i : ι) : (rows c x).val i = (c i).act (x.val i) := rfl

theorem rows_inner (x y : sections E) :
    ⟪vector U (rows c x), vector U (rows c y)⟫_ℂ = ⟪vector U y, vector U x⟫_ℂ :=
  tendsto_nhds_unique (inner_vector U _ _)
    ((inner_vector U y x).congr fun i => ((c i).inner_eq _ _).symm)

theorem rows_norm (x : sections E) : ‖vector U (rows c x)‖ = ‖vector U x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := congrArg Complex.re (rows_inner c U x x)
  exact ((inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans h).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)

/-- The conjugation of the limit space. -/
def limitAct : Space U E ≃ₗᵢ⋆[ℂ] Space U E :=
  (rows c).extendOfIsometry (vector U) (vector U) (dense_vector U) (dense_vector U) (rows_norm c U)

theorem limit_vector (x : sections E) : limitAct c U (vector U x) = vector U (rows c x) :=
  LinearEquiv.extendOfIsometry_eq (rows c) (vector U) (vector U) (dense_vector U)
    (dense_vector U) (rows_norm c U) x

def limit : Conjugation (Space U E) where
  act := limitAct c U
  twice x := by
    refine (dense_vector U).induction_on (p := fun x => limitAct c U (limitAct c U x) = x) x
      (isClosed_eq ((limitAct c U).continuous.comp (limitAct c U).continuous) continuous_id) fun x => ?_
    rw [limit_vector, limit_vector]
    exact congrArg (vector U) ((rows c).left_inv x)
  inner_eq x y := by
    have hc := (limitAct c U).continuous
    refine (dense_vector U).induction_on₂ (p := fun x y =>
      ⟪limitAct c U x, limitAct c U y⟫_ℂ = ⟪y, x⟫_ℂ)
      (isClosed_eq ((hc.comp continuous_fst).inner (hc.comp continuous_snd))
        (continuous_snd.inner continuous_fst)) (fun x y => ?_) x y
    rw [limit_vector, limit_vector, rows_inner]

/-- Row by row conjugation of a bounded family of operators. -/
def push (X : operators E) : operators E :=
  ⟨fun i => (c i).push (X.val i), by
    obtain ⟨C,hC⟩ := X.property
    exact ⟨C, fun i => ((c i).push_norm_le _).trans (hC i)⟩⟩

theorem limit_operator (X : operators E) (x : Space U E) :
    (limit c U).act (operator U X x) = operator U (push c X) ((limit c U).act x) := by
  change limitAct c U _ = operator U (push c X) (limitAct c U x)
  refine (dense_vector U).induction_on (p := fun x =>
    limitAct c U (operator U X x) = operator U (push c X) (limitAct c U x)) x
    (isClosed_eq ((limitAct c U).continuous.comp (operator U X).continuous)
      ((operator U (push c X)).continuous.comp (limitAct c U).continuous)) fun x => ?_
  rw [operator_vector, limit_vector, limit_vector, operator_vector]
  congr 1
  apply Subtype.ext
  funext i
  change (c i).act (X.val i (x.val i)) = (c i).act (X.val i ((c i).act ((c i).act (x.val i))))
  rw [(c i).twice]

variable [∀ i, CompleteSpace (E i)] {D : Flow E}

/-- The conjugations reverse the real time of the flow. -/
def Reverses (c : ∀ i, Conjugation (E i)) (D : Flow E) : Prop :=
  ∀ i z, (c i).push (D.T i z) = D.T i (-conj z)

variable {c} (h : Reverses c D)

include h

theorem limit_evolution {z : ℂ} (hz : 0 ≤ z.im) (x : Space U E) :
    (limit c U).act (D.evolution U z x) = D.evolution U (-conj z) ((limit c U).act x) := by
  rw [Flow.evolution, limit_operator, Flow.evolution]
  congr 2
  apply Subtype.ext
  funext i
  change (c i).push ((D.time z).val i) = _
  rw [D.time_apply hz, D.time_apply (show 0 ≤ (-conj z).im by simpa using hz), h]

theorem limit_regular (x : Space U E) (hx : x ∈ D.regular U) :
    (limit c U).act x ∈ D.regular U := by
  have hs : D.regular U ≤ pull (limit c U) (D.regular U) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (pull_closed _ (D.regular_closed U))
    rintro _ ⟨t,ht,x,rfl⟩
    change (limit c U).act _ ∈ D.regular U
    rw [limit_evolution U h (by simpa using ht.le)]
    exact D.evolution_mem U (by simpa using ht) _
  exact hs hx

/-- The conjugation of the space of heated vectors. -/
def regular : Conjugation (D.regular U) := restrict (limit c U) _ (limit_regular U h)

theorem regular_dynamics {z : ℂ} (hz : 0 ≤ z.im) (x : D.regular U) :
    (regular U h).act (D.dynamics U z x) = D.dynamics U (-conj z) ((regular U h).act x) := by
  apply Subtype.ext
  rw [D.dynamics_apply U (show 0 ≤ (-conj z).im by simpa using hz)]
  change (limit c U).act (D.dynamics U z x).val = D.evolution U (-conj z) ((limit c U).act x.val)
  rw [D.dynamics_apply U hz, limit_evolution U h hz]

theorem regular_compress (X : operators E) (x : D.regular U) :
    (regular U h).act (D.compress U X x) = D.compress U (push c X) ((regular U h).act x) := by
  apply Subtype.ext
  change (limit c U).act ((D.regular U).starProjection (operator U X x.val)) =
    (D.regular U).starProjection (operator U (push c X) ((limit c U).act x.val))
  rw [project _ _ (limit_regular U h), limit_operator]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Reality
end
