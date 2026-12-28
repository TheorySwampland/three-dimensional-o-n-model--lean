module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Chart
import Mathlib.Tactic.Positivity

/-! Each sequence of visits supplies its own coefficient arrays, with
one array shared by the inverse test, the stationary substitution and
the drift equation. The reference map and measured columns are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Asymptotics Selection.Path
open scoped Topology

variable {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {h : X → H} {l : Filter ℕ}
    {x : ℕ → E} {w ε : ℕ → ℝ} {k : ℕ}

/-- The same actual observations before selecting the initial point
on the stationary locus. The response space B and the space Λ of
letter laws need not be the table spaces. -/
structure Actual (S : ReferenceData X E V U T) (h : X → H) (l : Filter ℕ)
    (x : ℕ → E) (w ε : ℕ → ℝ) (k : ℕ) (B Λ : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  raw : ℕ → FormalMultilinearSeries ℝ X V
  u : ℕ → FormalMultilinearSeries ℝ X X
  φ : ℕ → FormalMultilinearSeries ℝ X E
  Y : ℕ → FormalMultilinearSeries ℝ E V
  g : ℕ → FormalMultilinearSeries ℝ E E
  coordinates : Meet.Coordinates l w S.detector raw u φ Y g
  base : ∀ᶠ n in l, x n = S.detector (origin (Y n) - S.Z 0)
  step : ∀ᶠ n in l, origin (g n) = x (n+1) - x n
  limit : Tendsto (fun n => origin (Y n)) l (𝓝 (S.Z 0))
  flat : ∀ v : X, ∀ j ≤ 1, Tendsto (fun n => u n j (fun _ => v)) l (𝓝 0)
  line : ∀ v : X, ∃ a, Expands (fun t => S.Z (t • v)) a ∧
    Tendsto (fun n => raw n 1 (fun _ => v)) l (𝓝 (a 1))
  arc : ArcTest l S.P S.jacobian (S.L ∘ S.Z) S.f (S.W ∘ S.Z) (S.D ∘ S.Z)
  readout : Λ → X
  channel : Λ → Λ
  stationary : StationaryReadings l h S.Z w readout channel raw u
  velocity : ℕ → B
  displacement : ℕ → X
  response : B →ₗ[ℝ] X
  injective : Function.Injective response
  upper : displacement =O[l] w
  lower : ∃ c > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → c * w n ≤ ‖velocity n‖
  first : ∀ η > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n →
    ‖displacement n - response (velocity n)‖ ≤ η * w n
  advance : (fun n => Meet.jet φ (k+1) displacement n - (x (n+1) - x n)) =O[l]
    Meet.error displacement (fun n => w n + w (n+1)) (k+1) 2
  op : Operator E T
  bound : ∃ C, op.Bounds C
  compatible : ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible op z
  p : FormalMultilinearSeries ℝ V (E →L[ℝ] U)
  d : FormalMultilinearSeries ℝ V (E →L[ℝ] E)
  table : HasFPowerSeriesAt S.W p (S.Z 0)
  drift : HasFPowerSeriesAt S.D d (S.Z 0)
  table_eq : Meet.Multiple l w (fun n => (S.L.compFormalMultilinearSeries (Y n)).derivSeries -
    substitute p (S.Z 0) (Y n)) g
  drift_eq : Meet.Multiple l w (fun n => (g n).derivSeries - substitute d (S.Z 0) (Y n)) g

namespace Actual

variable {B Λ : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (a : Actual S h l x w ε k B Λ)

omit [NormedSpace ℝ H] in
theorem near (a : Actual S h l x w ε k B Λ) : Tendsto x l (𝓝 0) :=
  ReferenceData.base_limit a.limit a.base

variable [l.NeBot] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

include a in
omit [NormedSpace ℝ H] in
theorem inverse (hw : Tendsto w l (𝓝 0)) (hz : AnalyticAt ℝ S.Z 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E) :
    ∃ (J : X ≃L[ℝ] E) (ψ : E → X),
      (J : X →L[ℝ] E) = S.jacobian ∧ HasStrictFDerivAt ψ (J.symm : E →L[ℝ] X) 0 ∧
      ψ 0 = 0 ∧ ∀ᶠ p in 𝓝 0, magnetic S.detector S.Z (ψ p) = p := by
  obtain ⟨J, ψ, hJ, _, hd, _, h₀, _, hr⟩ :=
    exists_inverse a.coordinates hw hz hdim a.flat a.line
  exact ⟨J, ψ, hJ, hd, h₀, hr⟩

variable [CompleteSpace U] [FiniteDimensional ℝ B]
    {ι : Type} [Fintype ι] [DecidableEq ι] {π : (ι → ℝ) → X}
    {α : ι →₀ ℕ} {y : ℕ → ι → ℝ} {L : ℝ}
    {J : X ≃L[ℝ] E} {ψ : E → X}

omit [FiniteDimensional ℝ X] in
include a in
theorem lifted (hZ : AnalyticAt ℝ S.Z 0) (hf : AnalyticAt ℝ S.f 0) (hf₀ : S.f 0 = 0)
    (hL : 0 < L) (hl : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ L * ‖S.f x‖ ∧ ‖S.f x‖ ≤ L * ‖h x‖)
    (hJ : (J : X →L[ℝ] E) = S.jacobian) (hd : HasStrictFDerivAt ψ (J.symm : E →L[ℝ] X) 0)
    (hz : ψ 0 = 0) (hψ : ∀ᶠ p in 𝓝 0, magnetic S.detector S.Z (ψ p) = p)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ n, 0 < w n)
    (hnext : (fun n => w (n+1)) =O[l] w)
    (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0) (hα : α ≠ 0) (hk : α.degree ≤ k+1)
    (he : Factored (h ∘ π) α 0)
    (hy : Tendsto y l (𝓝 0)) (hlift : ∀ᶠ n in l, π (y n) = ψ (x n)) :
    ∃ c > (0 : ℝ), ∃ b : ℝ, Drift l (ψ ∘ x) w ε S.f c b := by
  obtain ⟨b, hb, hb₀, he⟩ := he
  obtain ⟨C, hop⟩ := a.bound
  obtain ⟨r, hW⟩ := a.table
  obtain ⟨s, hD⟩ := a.drift
  have hn' := fun n => (hn n).le
  obtain ⟨hc, ht⟩ := ReferenceData.visit a.arc hZ hf hL.le hl hπ h₀ hα hb hb₀ he
    hψ hy hlift a.base a.step hk a.coordinates a.stationary hw hn' (Eventually.of_forall hn)
    hnext a.injective a.upper a.lower a.first a.advance hop a.compatible hW hD a.limit
    a.table_eq a.drift_eq
  have hm := hc.motion hw (Eventually.of_forall hn')
  let D := ‖(J.symm : E →L[ℝ] X)‖ + 1
  have hD' : 0 < D := by unfold D; positivity
  have hpos : ∀ᶠ n in l, 0 ≤ ‖h (ψ (x n))‖ ∧
      ‖h (ψ (x n))‖ ≤ L * D * ‖S.jacobian (S.f (ψ (x n)))‖ := by
    have hs := hd.continuousAt.tendsto.comp hm.near
    rw [hz] at hs
    filter_upwards [hs.eventually hl] with n h₁
    refine ⟨norm_nonneg _, h₁.1.trans ?_⟩
    rw [mul_assoc, ← hJ]
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hi := (J.symm : E →L[ℝ] X).le_of_opNorm_le (lt_add_one _).le
      (J (S.f (ψ (x n))))
    rw [ContinuousLinearEquiv.coe_coe, J.symm_apply_apply] at hi
    exact hi
  have hcont : ContinuousAt (fun p => S.jacobian (S.f (ψ p))) 0 :=
    S.jacobian.continuous.continuousAt.comp (hf.continuousAt.comp_of_eq hd.continuousAt hz)
  have hzero : S.jacobian (S.f (ψ 0)) = 0 := by rw [hz, hf₀, map_zero]
  have hp := ht.comparison hm.near hcont hzero (mul_pos hL hD') hpos
  obtain ⟨c, hc, d, hd', hstep⟩ := hp.drift hm hcont hzero hw (Eventually.of_forall hn')
  obtain ⟨c', hc', d', _, ht'⟩ := hstep.chart (f' := S.f) hc hd' hd hz
    (Eventually.of_forall fun n => by rw [← hJ, ContinuousLinearEquiv.coe_coe, J.symm_apply_apply])
  exact ⟨c', hc', d', ht'⟩

end Actual
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
