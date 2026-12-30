module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate inverses with summable tolerances produce coherent
backward trajectories. Their values are dense on every plane, so a
compactly supported motion can be tested first on these trajectories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open Filter Set MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel Local distance)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {N r q : ℕ → ℕ} {X Y : ℕ → Observable} {a b s t D M : ℝ}
    {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {x y : H}

open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)

variable [CompleteSpace H] {J : Conjugation H} {l : Flow (Motion H)} {v : ℝ → H}

def Backward (p : ℝ → H →L[ℂ] H) (v : ℝ → H) : Prop :=
  ∀ t s : ℝ, t ≤ s → p (s-t) (v s) = v t

variable (h : Heats J l p)
include h

private theorem dense_unit : DenseRange (p 1) := by
  change Dense (↑(LinearMap.range (p 1).toLinearMap) : Set H)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  apply h.heat_injective zero_le_one
  refine ext_inner_right ℂ fun y => ?_
  rw [← h.symmetric 1 zero_le_one,inner_zero_left]
  exact (Submodule.mem_orthogonal' _ _).mp hx _ ((Submodule.le_topologicalClosure _)
    (show p 1 y ∈ LinearMap.range (p 1).toLinearMap from ⟨y,rfl⟩))

theorem backward_dense (t : ℝ) : Dense {x | ∃ v, Backward p v ∧ v t = x} := by
  refine Metric.dense_iff.mpr fun x ε he => ?_
  let d := ε / 4
  have hd : 0 < d := by unfold d; positivity
  choose step hstep using fun (n : ℕ) (y : H) =>
    Metric.denseRange_iff.mp (dense_unit h) y (d*(1/2)^n) (by positivity)
  let R : ℕ → H := Nat.rec x step
  let f (s : ℝ) (n : ℕ) := p (t+n-s) (R n)
  have hstep' (s : ℝ) (n : ℕ) (hn : s ≤ t+n) :
      dist (f s n) (f s (n+1)) ≤ d*(1/2)^n := by
    have ha := sub_nonneg.mpr hn
    have he : R (n+1) = step n (R n) := rfl
    unfold f
    rw [Nat.cast_succ,show t+(n+1:ℝ)-s = t+n-s+1 by ring,h.add _ _ ha zero_le_one,
      dist_eq_norm,← map_sub,he]
    refine (h.contract _ ha _).trans ?_
    rw [← dist_eq_norm]
    exact (hstep n _).le
  have hlim (s : ℝ) : ∃ y, Tendsto (f s) atTop (𝓝 y) := by
    obtain ⟨k,hk⟩ := exists_nat_ge (s-t)
    suffices ∃ y, Tendsto (fun n => f s (n+k)) atTop (𝓝 y) by
      simpa only [tendsto_add_atTop_iff_nat] using this
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2)
      (d*(1/2)^k) (by norm_num) fun n => ?_)
    rw [show n+1+k = n+k+1 by omega]
    refine (hstep' s (n+k) ?_).trans_eq ?_
    · push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [pow_add]; ring
  choose v hv using hlim
  have hpair : Backward p v := by
    intro i j hij
    refine tendsto_nhds_unique (((p (j-i)).continuous.tendsto _).comp (hv j)) ?_
    refine (hv i).congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (j-t))] with n hn
    change f i n = p (j-i) (f j n)
    unfold f
    rw [← h.add _ _ (sub_nonneg.mpr hij) (by linarith),
      show j-i+(t+n-j)=t+n-i by ring]
  refine ⟨v t,?_,v,hpair,rfl⟩
  rw [Metric.mem_ball,dist_comm]
  have hclose := dist_le_of_le_geometric_of_tendsto₀ (1/2) d (by norm_num)
    (fun n => hstep' t n (le_add_of_nonneg_right (Nat.cast_nonneg n))) (hv t)
  have hfirst : f t 0 = x := by unfold f; rw [Nat.cast_zero,add_zero,sub_self,h.zero]; rfl
  rw [hfirst] at hclose
  rw [show d / (1 - 1 / 2) = ε/2 by unfold d; ring] at hclose
  exact hclose.trans_lt (half_lt_self he)

variable [CompleteSpace P.E]

theorem backward_pair (hv : Backward p v) (g : Planes C N j p)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hM : 0 < M) (hx : Priced ↑u r X M) (hbt : 32*b ≤ t) (hy : Reading C N j X t y) :
    Against C N j v X (⟪y,v t⟫_ℂ).re := by
  refine ⟨hx.mono fun _ hi => hi.1,?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  have hl := test_limit (g.unique_later hb hr hM hx hbt hy hs) (radius_limit g.top (by linarith)) (v s)
  rwa [← h.symmetric _ (sub_nonneg.mpr hs),hv _ _ hs] at hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
