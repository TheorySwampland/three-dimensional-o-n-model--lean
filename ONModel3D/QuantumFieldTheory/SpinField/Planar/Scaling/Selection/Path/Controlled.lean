module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Scale.Existence

/-! Construct the two trajectories on a common control. The stationary
one is obtained by iteration from the initial values of the polynomial.
Its fixed field may be evaluated at any stronger positive weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Set Residue

variable {X E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    (S : ReferenceData X E V U T) (A : Operator E T)
    (Y : FormalMultilinearSeries ℝ E V) (g : FormalMultilinearSeries ℝ E E)
    (k : ℕ) (v : ℝ → E) (a : ℝ)

def trajectory : Flow E T :=
  let Z := Scale.limit A (initial S (origin Y)) (deriv v) a
  let M := S.polynomial k Y g
  { v := v
    velocity := deriv v
    drift := {
      actual := M.g
      reference := Scale.feedback A Z (deriv v) (origin g)
      field := M.D ∘ v
      fixed := A.feedback ∘ Z 1
      error := 0 }
    table := fun r => {
      actual := M.Y r
      reference := Z r
      field := M.W r ∘ v
      fixed := A.response r (r / 2) ∘ Z (r / 2)
      error := 0 } }

theorem trajectory_evaluation : Evaluation (trajectory S A Y g k v a) k Y
    (S.L.compFormalMultilinearSeries Y) g S.W S.D := by
  refine ⟨rfl, fun _ _ => rfl, ?_⟩
  intro r hr
  refine ⟨S.R r, (S.rows r hr).1, ?_, fun _ _ => rfl⟩
  funext x
  change S.R r (S.L (Y.partialSum (k+1) x)) =
    S.R r ((S.L.compFormalMultilinearSeries Y).partialSum (k+1) x)
  simp only [FormalMultilinearSeries.partialSum, map_sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

variable {S A Y a v k} {C R : ℝ} [∀ r, CompleteSpace (T r)]
    (J : Scale.Reserve A (initial S (origin Y)) C R)
    (hv : Travel v (deriv v)) (hs : Scale.Small a C R) (hl : Travel.length (deriv v) < a)
include J hv hs hl

theorem trajectory_along (he : ∀ t ∈ Icc (0 : ℝ) 1, S.Compatible A (Y.partialSum (k+1) (v t))) :
    A.Along (trajectory S A Y g k v a) := by
  have h := J.solves hv hs hl (origin g)
  refine ⟨fun r hr t ht => ⟨(he t ht).mem r hr, h.mem r hr t ht⟩,
    fun r hr s hs' t ht => ⟨(he t ht).table r hr s hs', ?_⟩, fun t ht => ⟨(he t ht).last, rfl⟩⟩
  exact J.response_limit hv hs hl hr ⟨half_pos hr.1, half_lt_self hr.1⟩ hs' ht

theorem trajectory_bounded (k : ℕ) :
    ∃ B : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((trajectory S A Y g k v a).table r).actual (v t)‖ +
        ‖((trajectory S A Y g k v a).table r).reference t‖ ≤ B := by
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Y.partialSum_continuous (k+1)).comp_continuousOn hv.continuous)
  obtain ⟨B, hb⟩ := (J.solves hv hs hl (origin g)).bounded
  exact ⟨M + B, fun r hr t ht => add_le_add ((initial_bound (S := S) _ hr).trans (hm t ht))
    (hb r hr t ht)⟩

theorem trajectory_solution [FiniteDimensional ℝ E] (hA : A.Bounds C)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, S.Compatible A (Y.partialSum (k+1) (v t))) :
    (trajectory S A Y g k v a).Solution A := by
  have h := J.solves hv hs hl (origin g)
  refine Flow.Solution.of_evaluation hA (trajectory_along g J hv hs hl he)
    (trajectory_evaluation S A Y g k v a) hv.start hv.ac rfl h.continuous
    (trajectory_bounded g J hv hs hl k) ?_ ?_
  · intro t _
    change Scale.feedback _ _ _ (origin g) t = (S.polynomial k Y g).g 0 + _
    rw [S.polynomial_zero k Y g]
    rfl
  intro r hr t ht
  change Scale.limit _ _ _ _ _ _ = S.R r (S.L (Y.partialSum (k+1) 0)) + _
  rw [partialSum_zero]
  exact J.equation hv hs hl hr ⟨half_pos hr.1, half_lt_self hr.1⟩ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
