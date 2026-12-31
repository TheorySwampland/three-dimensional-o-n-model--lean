module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Linear
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Result

/-! Fourth moments suffice after any local update preserving the outer
projection. The exterior words see the original and updated observables
with exactly the same normalization on every sufficiently fine mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable width ball)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Projection (P D vec)
open Determinant (predict)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u s : ℕ → ℕ} {Y Z : ℕ → Observable} {p : Ultrafilter ℕ} {t : Spacing}

private theorem pairing (ν : State) (V W : Observable) :
    (∫ σ, V σ * W σ ∂ν.toMeasure) = ⟪vec ν V,vec ν W⟫_ℝ := by
  rw [real_inner_comm]
  change _ = ⟪ContinuousMap.toLp 2 ν.toMeasure ℝ W, ContinuousMap.toLp 2 ν.toMeasure ℝ V⟫_ℝ
  rw [ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial]

theorem Observed.of_projection {hS : IsRawField S} {hu : ∀ i, 0 < u i}
    {Δ : ℝ} {x : Read.space Q Δ} (ho : Observed ν hS f Q Δ hu p t Y x)
    (he : ∀ᶠ i in p, P ν (width t.val (u i)) (vec ν (Y i)) =
      P ν (width t.val (u i)) (vec ν (Z i))) :
    Observed ν hS f Q Δ hu p t Z x := by
  intro w
  refine (ho w).congr' ?_
  filter_upwards [he] with i hi
  have ha := Projection.P_fixed ν
    (observation_exterior ν hS f Q Δ t (Read.atom w) (hu i))
  rw [pairing,pairing,← ha,← Projection.P_inner,hi,Projection.P_inner]

variable {x : Read.space Q (dimension f Q)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ht : 256 ≤ t.val) (ht' : ∃ n : ℕ, (n:ℝ) = t.val)
    (hobs : Observed ν hS f Q (dimension f Q) h.pos p t Y x)
include hν hS hf hQ h hk ht ht' hobs

theorem norm_of_projection
    (hsup : ∀ᶠ i in p, DependsOn (Z i) (ball (2*(u i:ℝ)) : Set Site))
    (hfour : ∃ C : ℝ, ∀ᶠ i in p, (∫ σ, Z i σ ^ 4 ∂ν.toMeasure) ≤ C)
    (he : ∀ᶠ i in p, P ν (width t.val (u i)) (vec ν (Y i)) =
      P ν (width t.val (u i)) (vec ν (Z i))) :
    Tendsto (fun i => D ν (Y i) (width t.val (u i))) (p : Filter ℕ) (𝓝 ‖x‖) := by
  refine (norm hν hS hf hQ h hk ht ht' (hobs.of_projection he) hsup hfour).congr' ?_
  filter_upwards [he] with i hi
  rw [D,D,hi]

theorem norm_predict
    (hsup : ∀ᶠ i in p, DependsOn (predict betaChi (ball (3*(s i:ℝ))) (Y i))
      (ball (2*(u i:ℝ)) : Set Site))
    (hfour : ∃ C : ℝ, ∀ᶠ i in p,
      (∫ σ, predict betaChi (ball (3*(s i:ℝ))) (Y i) σ ^ 4 ∂ν.toMeasure) ≤ C)
    (hs : ∀ i, u i = 2*s i) :
    Tendsto (fun i => D ν (Y i) (width t.val (u i))) (p : Filter ℕ) (𝓝 ‖x‖) := by
  refine norm_of_projection hν hS hf hQ h hk ht ht' hobs
    (Z := fun i => predict betaChi (ball (3*(s i:ℝ))) (Y i)) hsup hfour ?_
  refine .of_forall fun i => (Projection.P_nested (NonGaussian.Threshold.state_of_free hν).gibbs
    (Bond.ball_mono ?_) _).symm
  rw [width,hs i,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (s i)),
    Nat.cast_nonneg (α := ℝ) (s i)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic
end
