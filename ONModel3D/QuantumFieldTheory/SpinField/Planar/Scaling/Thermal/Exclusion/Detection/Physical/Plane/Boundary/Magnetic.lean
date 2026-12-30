module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding

/-! The common coupling identifies every magnetic vector with an
ordinary square-integrable field reading. A translation in the wall
coordinates gives exactly the moving turn in the coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open NonGaussian (betaChi)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch (Reading WeakZero)
open Recovery.Plane.Transport (embed embedded)
open Collar (Sample)
open scoped Topology InnerProductSpace BoundedContinuousFunction

local notation "Spin" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {l : Filter ι} {j : ι → ℕ}
    {V : ι → Lp ℝ 2 ρ} {Z : ι → Reading} {b : ℕ → ℕ} {c : ℝ}

open Stiffness.Markov (reindex)
open Selection.Network.Eliminate.Origin.Outside (turn turn_apply)
open Detection.Positive.Cross (Frame Space)
open Selection.Threshold (Fiber)
open Calibration (forward_preserving)
open Recovery.Plane (Realization)
open Detection.Mixing (pull)

variable {P : Fiber} {C : Frame P l} {X : ℕ → Spin → Field 2}
  {W : ι → Space} {x : P.E}

omit [IsProbabilityMeasure ρ] in
theorem upright (r : Realization ρ ν.toMeasure Q π G X)
    (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    MeasurePreserving (reindex (turn 0) ∘ π n) ρ vacuum :=
  (forward_preserving hν).comp (r.mesh n)

/-- Every magnetic vector has an ordinary strong field realization. -/
def Magnetic (r : Realization ρ ν.toMeasure Q π G X)
    (hν : IsFreeBoundaryState betaChi ν) (j : ι → ℕ) (C : Frame P l) : Prop :=
  ∀ x ∈ P.magnetic, ∃ y : Lp ℝ 2 Q.toMeasure,
    Tendsto (fun i => embed (upright r hν (j i)) (C.lift i x)) l (𝓝 (embed r.field y))

omit [IsProbabilityMeasure ρ] in
theorem Magnetic.pullback {κ : Type*} {m : Filter κ} {g : κ → ι}
    {r : Realization ρ ν.toMeasure Q π G X} {hν : IsFreeBoundaryState betaChi ν}
    (hd : Magnetic r hν j C) (hg : Tendsto g m l) :
    Magnetic r hν (j ∘ g) (pull C hg) := by
  intro x hx
  obtain ⟨y,hy⟩ := hd x hx
  exact ⟨y,hy.comp hg⟩

def centered (m : ℕ) (Z : Reading) : Reading := Z ∘ shift (Pi.single 2 (-(m:ℤ)))

theorem shift_turn (m : ℕ) (σ : Spin) :
    shift (Pi.single 2 (-(m:ℤ))) (reindex (turn 0) σ) = reindex (turn m) σ := by
  funext y
  refine congrArg σ ?_
  change turn 0 ((Pi.single 2 (- (m:ℤ)):Site) + y) = turn m y
  simp [turn_apply,sub_eq_add_neg,add_comm]

theorem Magnetic.zero {r : Sample h ρ π G} {hν : IsFreeBoundaryState betaChi ν}
    (hd : Magnetic r hν j C) (hS : IsRawField S)
    (hb : Tendsto (fun n => (Window.mesh h n).val * (b n:ℝ)) atTop (𝓝 c))
    (hj : Tendsto j l atTop) (hm : ∀ i, Measurable (Z i)) (hz : WeakZero h l j Z)
    (hw : ∀ i, ‖W i‖ ≤ 1 ∧ ⇑(W i) =ᵐ[vacuum] centered (b (j i)) (Z i))
    (hx : x ∈ P.magnetic) :
    Tendsto (fun i => ⟪W i,C.lift i x⟫_ℝ) l (𝓝 0) := by
  let V (i) := embed (upright r hν (j i)) (W i)
  have hv : ∀ i, ‖V i‖ ≤ 1 ∧ ⇑(V i) =ᵐ[ρ] Z i ∘ (reindex (turn (b (j i))) ∘ π (j i)) := by
    intro i
    refine ⟨((embed _).norm_map _).trans_le (hw i).1,?_⟩
    refine (embedded (upright r hν (j i)) (hw i).2).trans (.of_forall fun ξ => ?_)
    exact congrArg (Z i) (shift_turn _ _)
  obtain ⟨y,hy⟩ := hd x hx
  have ht := weak_turn r hν hS hb hj hm hz hv y
  refine ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (tendsto_iff_dist_tendsto_zero.mp hy))
  rw [dist_comm,← (embed (upright r hν (j i))).inner_map_map]
  exact pair_bound (hv i).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
