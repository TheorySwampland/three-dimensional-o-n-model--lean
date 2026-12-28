module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

/-! Assemble a visit on a principalization chart. The substitution
estimates are required only at real stationary letters approaching the
base point. The path, the projections and both analytic errors are
constructed here using the same table and the same two fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Asymptotics Selection.Path
open scoped Topology ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {π : (ι → ℝ) → X}
    {l : Filter ℕ} {A : Operator E T} {k : ℕ}
    {Y : ℕ → FormalMultilinearSeries ℝ E V} {g : ℕ → FormalMultilinearSeries ℝ E E}
    {y : ℕ → ι → ℝ} {i : ℕ → ι}

variable {H B Λ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {h : X → H} {w ε : ℕ → ℝ} {x : ℕ → E} {ψ : E → X}
    {raw : ℕ → FormalMultilinearSeries ℝ X V} {u : ℕ → FormalMultilinearSeries ℝ X X}
    {φ : ℕ → FormalMultilinearSeries ℝ X E} {X₀ : Λ → X} {step : Λ → Λ}

/-- The depth and prediction hypotheses use the actual letters at
two adjacent scales and a single selected stationary law p per visit.
Only the selected displacement a is evaluated at positive orders. -/
def StationaryReadings (l : Filter ℕ) (h : X → H) (Z : X → V) (w : ℕ → ℝ)
    (X₀ : Λ → X) (step : Λ → Λ) (raw : ℕ → FormalMultilinearSeries ℝ X V)
    (u : ℕ → FormalMultilinearSeries ℝ X X) : Prop :=
  ∀ z : ℕ → X, Tendsto z l (𝓝 0) → (∀ᶠ n in l, h (z n) = 0) →
    ∃ (a : ℕ → X) (p : ℕ → Λ) (M : ℕ) (cut : ℕ → ℕ → V →L[ℝ] V)
      (layer : ℕ → ℕ → ℕ → FormalMultilinearSeries ℝ X V),
      2 ≤ M ∧ Tendsto a l (𝓝 0) ∧ Meet.Mixed l a (Meet.scale a w M) X₀ step p u ∧
      Meet.Estimate l (Meet.scale a w M) raw (Z ∘ z) cut layer ∧
      Meet.Prediction l a (Meet.scale a w M) (Z ∘ z) cut layer

variable [l.NeBot] [CompleteSpace E] [CompleteSpace U] {L C : ℝ}
    {b : (ι → ℝ) → H} {α : ι →₀ ℕ}
    {v : ℕ → B} {z : ℕ → X} {response : B →ₗ[ℝ] X}
    {p : FormalMultilinearSeries ℝ V (E →L[ℝ] U)}
    {d : FormalMultilinearSeries ℝ V (E →L[ℝ] E)} {r s : ℝ≥0∞}

theorem ReferenceData.visit
    (harc : ArcTest l S.P S.jacobian (S.L ∘ S.Z) S.f (S.W ∘ S.Z) (S.D ∘ S.Z))
    (hZ : AnalyticAt ℝ S.Z 0) (hf : AnalyticAt ℝ S.f 0)
    (hL : 0 ≤ L) (hl : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ L * ‖S.f x‖ ∧ ‖S.f x‖ ≤ L * ‖h x‖)
    (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0)
    (hα : α ≠ 0) (hb : ContinuousAt b 0) (hn : b 0 ≠ 0)
    (he : (h ∘ π) =ᶠ[𝓝 0] fun y => mono α y • b y)
    (hψ : ∀ᶠ p in 𝓝 0, magnetic S.detector S.Z (ψ p) = p)
    (hy : Tendsto y l (𝓝 0)) (hlift : ∀ᶠ n in l, π (y n) = ψ (x n))
    (hx : ∀ᶠ n in l, x n = S.detector (origin (Y n) - S.Z 0))
    (hg : ∀ᶠ n in l, origin (g n) = x (n+1) - x n)
    (hk : α.degree ≤ k+1) (hc : Meet.Coordinates l w S.detector raw u φ Y g)
    (hread : StationaryReadings l h S.Z w X₀ step raw u)
    (hw : Tendsto w l (𝓝 0)) (hw₀ : ∀ n, 0 ≤ w n) (hw' : ∀ᶠ n in l, 0 < w n)
    (hnext : (fun n => w (n+1)) =O[l] w)
    (hj : Function.Injective response) (hz : z =O[l] w)
    (hv : ∃ c > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → c * w n ≤ ‖v n‖)
    (hresp : ∀ η > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → ‖z n - response (v n)‖ ≤ η * w n)
    (hstep : (fun n => Meet.jet φ (k+1) z n - (x (n+1) - x n)) =O[l]
      Meet.error z (fun n => w n + w (n+1)) (k+1) 2)
    (hop : A.Bounds C) (hA : ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible A z)
    (hW : HasFPowerSeriesOnBall S.W p (S.Z 0) r) (hD : HasFPowerSeriesOnBall S.D d (S.Z 0) s)
    (ht : Tendsto (fun n => origin (Y n)) l (𝓝 (S.Z 0)))
    (hm : Meet.Multiple l w (fun n => (S.L.compFormalMultilinearSeries (Y n)).derivSeries -
      substitute p (S.Z 0) (Y n)) g)
    (hm' : Meet.Multiple l w (fun n => (g n).derivSeries - substitute d (S.Z 0) (Y n)) g) :
    Column l x w ε z v response ∧
    Transport T l x w (fun n => ‖h (ψ (x n))‖) (fun p => S.jacobian (S.f (ψ p))) := by
  obtain ⟨r₀, K, reg⟩ := chart harc hZ hf hW.analyticAt hD.analyticAt hL hl hπ h₀ hα hb hn he
  choose i hi using fun n => exists_smallest hα (y n)
  have hs := Eventually.of_forall (f := l) hi
  obtain ⟨ht₀, hz₀⟩ := start_stationary reg.principal hπ.continuousAt h₀ hy hs
  obtain ⟨a, q, M, cut, layer, hM, ha, hmix, hest, hpred⟩ := hread _ ht₀ hz₀
  have hsmall : Meet.Small l a w := ⟨ha, hw, Eventually.of_forall hw₀⟩
  have hraw := hest.raw_bound hpred hsmall hw' hM (by decide) (k+1)
  have hu := hmix.drift hc.letter hsmall hM (k+1)
  have hpath := alignment h₀ hψ ht hx hlift i (k+1) φ g
  have halong := along hA hZ.continuousAt hπ.continuousAt h₀ hc.table ht hy i (k+1) g
  refine of_coefficients (q := fun n => S.L.compFormalMultilinearSeries (Y n)) reg
    (fun n => S.polynomial (k+1) (Y n) (g n)) y i hk hy hs ?_ hc hsmall hpath hraw hu
    (base_limit ht hx) hw₀ hnext hj hz hv hresp hstep hop halong hW hD ht hm hm'
    (Eventually.of_forall fun n => S.evaluation π (k+1) (Y n) (g n) (y n) (i n))
  filter_upwards [hg, hlift] with n h₁ h₂
  refine ⟨(S.polynomial_zero (k+1) (Y n) (g n)).trans h₁, ?_, ?_⟩
  · change S.jacobian (S.f (π (y n))) = _
    rw [h₂]
  change ‖h (π (y n))‖ = _
  rw [h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
