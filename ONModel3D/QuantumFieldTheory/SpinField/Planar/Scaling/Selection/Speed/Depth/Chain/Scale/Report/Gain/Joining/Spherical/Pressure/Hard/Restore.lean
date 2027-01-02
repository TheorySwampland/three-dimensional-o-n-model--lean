module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Pass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose a common seminorm before the stationary point. Restore the
collision set in the true generating function on the very same samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

variable {ε δ : ℝ} {f : SpinTest 2}

open Real (exp)

open MeasureTheory Filter
open Pressure.Convolution.Raw (Priced)
open scoped Topology

theorem vacuum (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment p.L w = 1)
    (f : SpinTest 2) : Moment.diagonal p.K f 0 = 1 := by
  let w : Flow.Family := ⟨0,Fin.elim0⟩
  have hw : Mark.Interior w := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hh : Mark.moment (Grade.law p.K p.δ) w = 1 := h₀ w rfl
  rw [Grade.Raw.law_word p.exchangeable hw] at hh
  change (∏ i : Fin 0, _) * p.K 0 _ _ = _ at hh
  rw [Fintype.prod_empty,one_mul] at hh
  have hk (c : Fin 0 → Fin 2) (x : Config 2 0) : p.K 0 c x = 1 := by
    rw [Subsingleton.elim c (fun i => (w.2 i).color),
      Subsingleton.elim x (fun i => (w.2 i).center)]
    exact hh
  rw [Moment.diagonal,Moment.mixed,Fintype.sum_unique]
  simp only [Moment.density,hk,Fintype.prod_empty,mul_one,integral_const,smul_eq_mul,mul_one,
    Measure.real,volume_pi,Measure.pi_univ,ENNReal.toReal_one]

variable {I : Type} [Fintype I] {s : Atlas.Resolution} {O : Atlas.Instrument s I}
    {Q : FieldLaw 2} {v : Schedule} {D T d τ : ℝ}

omit [Fintype κ] in
theorem small_cost (v : Schedule) (D : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      cost (tax M r * ε) (5/4+v.σ) < 1 ∧
      4*(D*exp M.loss*cost (tax M r * ε) (5/4+v.σ)) ≤ 1-cost (tax M r * ε) (5/4+v.σ) := by
  let g := fun ε => cost (tax M r * ε) (5/4+v.σ)
  have h : Continuous g := by unfold g cost; fun_prop
  have hz : g 0 = 0 := by simp only [g,cost,mul_zero,zero_mul]
  refine ((h.continuousAt.eventually (gt_mem_nhds (by rw [hz]; norm_num : g 0 < 1))).and
    ?_).filter_mono nhdsWithin_le_nhds
  have hc : Continuous fun ε => 1 - g ε - 4*(D*exp M.loss*g ε) :=
    (continuous_const.sub h).sub ((h.const_mul _).const_mul _)
  exact (hc.continuousAt.eventually (lt_mem_nhds
    (by rw [hz]; norm_num : 0 < 1-g 0-4*(D*exp M.loss*g 0)))).mono
      fun _ hy => (sub_pos.mp hy).le

def errorBudget (M : Model F) (s : Atlas.Resolution) (v : Schedule) (T D r ε : ℝ) :=
  errorCost s T (D*exp M.loss) (cost (tax M r * ε) (5/4+v.σ)) v.σ

theorem restore_fits (hf : Fit F) (hr : 0 < r) (hu : r ≤ 1) (hr' : 1 ≤ M.radius)
    (hs : shift M ≤ 1/4) (hd : 0 ≤ p.δ) (he : p.δ ≤ 1)
    (hD : 0 < D) (h : ∀ {J : Type} (u : J → Atlas.Space) (S : Finset J), Priced p M u r S D)
    (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment p.L w = 1)
    (hσ : v.σ ≤ 1/8) (hb : v.b = s.b) (hT : 0 ≤ T) (hε : 0 < ε)
    (ht : cost (tax M r * ε) (5/4+v.σ) < 1)
    (hm : 4*(D*exp M.loss*cost (tax M r * ε) (5/4+v.σ)) ≤
      1-cost (tax M r * ε) (5/4+v.σ))
    (hfit : ∀ᶠ N : ℕ in atTop, ∃ x : Sample O N, x.Fits v Q (test ε) d τ (polynomial s N T p.K)) :
    ∀ᶠ N : ℕ in atTop, ∃ x : Sample O N, x.Fits (enlarge v (errorBudget M s v T D r ε))
      Q (test ε) d τ (Moment.generate p.K) := by
  have hα : 2*(5/4+v.σ) < 3 := by linarith only [hσ]
  have hg (f : SpinTest 2) (h' : test ε f ≤ 1) :=
    envelope M p hf hr hu hr' hs hd he hD h hε (small hε h')
  refine eventual (errorCost_nonneg s hT (mul_pos hD (Real.exp_pos _)).le ht)
    (fun f hf => (hg f hf).positive v.decay.le hα ht (vacuum p h₀ f) hm)
    (fun N => polynomial s N T p.K) ?_ hfit
  refine Eventually.of_forall fun N f hf => ?_
  rw [Schedule.ρ,hb]
  exact (hg f hf).approximate s N hT v.decay.le hα ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
