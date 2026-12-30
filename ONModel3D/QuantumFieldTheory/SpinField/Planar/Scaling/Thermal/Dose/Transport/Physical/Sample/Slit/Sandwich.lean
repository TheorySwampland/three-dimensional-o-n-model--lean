module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Advance

/-! Once a displaced slit lies later than the magnetic slab, its
matrix element only uses the magnetic vacuum vector and the incoming
plane forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

theorem flip_upper (hx : DependsOn X (Stiffness.Markov.lower 2 (-1))) :
    DependsOn (reverse X) (Stiffness.Markov.upper 2 1) := by
  intro σ τ he
  apply hx
  intro z hz
  refine he (mirror 2 0 z) ?_
  change 1 ≤ mirror 2 0 z 2
  rw [Stiffness.Markov.mirror_apply]
  change z 2 ≤ -1 at hz
  omega

theorem sandwich {T : Square.Map h} {K : Kernel (Patch h)}
    (hh : 1 ≤ h) (hK : FiniteRank K) (hT : Implements K T)
    (hx : DependsOn X (Stiffness.Markov.lower 2 (-1))) (hy : DependsOn Y (Stiffness.Markov.upper 2 0)) :
    (∫ σ, X σ * reverse (read h K) σ * Y σ ∂vacuum) =
      ⟪(extension hh).act T (project0 X),project0 Y⟫_ℝ := by
  have hs : DependsOn (reverse (read h K * reverse X)) (Stiffness.Markov.lower 2 0) :=
    fun _ _ e => congrArg₂ (· * ·) (Opposite.before K e) (before_zero (flip_upper hx) e)
  have he : reverse (read h K * reverse X) = reverse (read h K) * X := by
    change reverse (read h K) * reverse (reverse X) = _
    rw [reverse_twice]
  rw [← project_reverse X,← read_after hh hK hT (flip_upper hx),real_inner_comm,
    folded (reverse_lower hy) hs,he]
  exact integral_congr_ae (.of_forall fun σ => by dsimp only; rw [ContinuousMap.mul_apply]; ring)

theorem sandwich_time {T : Square.Map h} {K : Kernel (Patch h)}
    (hh : 1 ≤ h) (hK : FiniteRank K) (hT : Implements K T) (p : ℤ)
    (hx : DependsOn (atTime (-p) X) (Stiffness.Markov.lower 2 (-1)))
    (hy : DependsOn (atTime (-p) Y) (Stiffness.Markov.upper 2 0)) :
    (∫ σ, X σ * atTime p (reverse (read h K)) σ * Y σ ∂vacuum) =
      ⟪(extension hh).act T (project0 (atTime (-p) X)),project0 (atTime (-p) Y)⟫_ℝ := by
  rw [← sandwich hh hK hT hx hy]
  let F := X * atTime p (reverse (read h K)) * Y
  refine (shifted_integral (Pi.single 2 (-p)) F).symm.trans ?_
  have he : transport (Pi.single 2 (-p)) F =
      atTime (-p) X * atTime (-p) (atTime p (reverse (read h K))) * atTime (-p) Y := rfl
  rw [he,time_add,neg_add_cancel,time_zero]
  rfl

open Selection.Threshold (Fiber)
open Cone (Realizes Acts Member)
open Positive.Cross (Frame)
open Positive.Cross.Ratio (frame step)
open Delete.Exterior (Motion System)
open Mixing (RegularHeat Advances)

variable {ι : Type*} {l : Filter ι} {U : Ultrafilter ι}
    {P : Fiber} [CompleteSpace P.E] {F : Frame P l} {A : Frame P (U : Filter ι)}
    {G : Motion P} {J : ℕ} {b a t : ℝ} {N m : ι → ℕ}
    {v : ι → State} {x y o : P.E} {T : P.E →L[ℝ] P.E}

theorem Lift.sandwich (L : Lift (frame A G a) N a T) {X Y : ι → Observable} (p : ι → ℤ)
    (hx : ∀ᶠ i in U, DependsOn (atTime (-p i) (X i)) (Stiffness.Markov.lower 2 (-1)))
    (hy : ∀ᶠ i in U, DependsOn (atTime (-p i) (Y i)) (Stiffness.Markov.upper 2 0))
    (hu : Realizes (frame A G a) (fun i => project0 (atTime (-p i) (X i))) x)
    (hv : Realizes (frame A G a) (fun i => project0 (atTime (-p i) (Y i))) y) :
    Tendsto (fun i => ∫ σ, X i σ * atTime (p i) (reverse (L.sample i)) σ * Y i σ ∂vacuum)
      (U : Filter ι) (𝓝 ⟪T x,y⟫_ℝ) := by
  refine ((L.acts.forward _ _ hu).pair hv).congr' ?_
  filter_upwards [hx,hy,L.good] with i hi hj hk
  exact (sandwich_time (L.width i) hk.1 hk.2.1 _ hi hj).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
