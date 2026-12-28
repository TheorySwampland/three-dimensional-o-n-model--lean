module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Oscillation

/-! # Recurrence from finite update tests on the actual lattice columns -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable {T : ℕ → Stencil} {R : ℕ → ℕ} {F : ℕ → Observable}
    {e : Experiment ν} {B q : ℝ}

/-- The initial test and all difference tests can use different
columns and different finite volumes. Neither a common projection
nor a uniform bound on the unconditioned amplitudes is required. -/
theorem sparse_of_oscillation (hν : IsFreeBoundaryState betaChi ν)
    (he : e.mirror = mirrors T R ν) (h : Source T R F)
    (hB : 0 ≤ B) (hb : ∀ᶠ d in atTop, Oscillation d (F d) B)
    (hd : ∀ η : ℝ, 0 < η → ∀ᶠ d in atTop, Oscillation (2*d) (F (2*d) - F d) η) :
    (e.trial hν).Sparse :=
  (Stable.of_oscillation hν hd).sparse hν he h (hb.mono fun _ hn => (hn.adjust hν hB).lift)

def response (T : ℕ → Stencil) (R : ℕ → ℕ) (n : ℕ) : Observable :=
  divergence (weighted (T n) (R n) (stride n))

theorem all_scales (hν : IsFreeBoundaryState betaChi ν)
    (hq : 0 < q) (hB : 0 ≤ B) (h : ∀ᶠ n in atTop,
      Oscillation (stride n) (response T R n - response T R (n/2)) (B / (n:ℝ)^q)) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) :=
  (Refinement.of_power (F := response T R) hq hB stride_mono
    (h.mono fun _ hn => hn.adjust hν (by positivity))).vanishes hν

/-- Exact local refreshes have no size restriction and can be
taken at every single lattice step. -/
theorem refresh_limit (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ᶠ n in atTop, ∃ (Λ : Finset Site) (U : Column), Interior Λ 0 ∧ Ready U ∧
      response T R (n+1) - response T R n = divergence (U - refresh Λ U)) :
    Tendsto (Mirror.reading (mirrors T R ν)) atTop (𝓝 0) := by
  apply Refinement.vanishes _ hν
  have hp : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    omega
  apply Refinement.zero hp
  filter_upwards [hp.eventually h,eventually_gt_atTop 0] with n hn hd
  obtain ⟨Λ,U,hΛ,hU,he⟩ := hn
  rw [Nat.sub_add_cancel hd] at he
  refine ⟨by omega,stride_mono (by omega),?_⟩
  change Adjustment ν (stride n) (response T R n - response T R (n-1)) 0
  rw [he]
  exact adjustment_refresh hν hΛ hU _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
