module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

/-! The same moving expansions serve for the column correction, the
meeting with the stationary letters, and the comparison of the two
controlled trajectories. These yield both inputs to `HasChart.of_path`. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set Asymptotics Residue
open scoped Topology ENNReal

variable {ι X E V H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {l : Filter ℕ} [l.NeBot] {F : Frame ι X E T} {h : (ι → ℝ) → H}
    {α : ι →₀ ℕ} {r K : ℝ} {k : ℕ}
    {x : ℕ → E} {w ε d : ℕ → ℝ} {f : E → E}
    {P : V →L[ℝ] E} {a z : ℕ → X} {Z : ℕ → V}
    {raw : ℕ → FormalMultilinearSeries ℝ X V} {u : ℕ → FormalMultilinearSeries ℝ X X}
    {φ : ℕ → FormalMultilinearSeries ℝ X E} {Y : ℕ → FormalMultilinearSeries ℝ E V}
    {g : ℕ → FormalMultilinearSeries ℝ E E}
    {U B : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {v : ℕ → B} {response : B →ₗ[ℝ] X}
    {q : ℕ → FormalMultilinearSeries ℝ E U} {W : V → E →L[ℝ] U} {D : V → E →L[ℝ] E}
    {p : FormalMultilinearSeries ℝ V (E →L[ℝ] U)} {b : FormalMultilinearSeries ℝ V (E →L[ℝ] E)}
    {Z₀ : V} {R R' : ℝ≥0∞} {op : Operator E T} {C : ℝ}

/-- The actual-layer hypotheses are linear response, displacement
and stationary-letter evaluations, and bounded coefficient identities.
The control estimate is derived uniformly on all the short paths. -/
theorem of_coefficients (reg : Regular l F h α r K)
    (A : ℕ → Moving E T) (y : ℕ → ι → ℝ) (i : ℕ → ι)
    (hk : α.degree ≤ k+1) (hy : Tendsto y l (𝓝 0))
    (hs : ∀ᶠ n in l, Smallest α (y n) (i n))
    (he : ∀ᶠ n in l, (A n).g 0 = x (n+1) - x n ∧ F.b (y n) = f (x n) ∧ ‖h (y n)‖ = d n)
    (hc : Meet.Coordinates l w P raw u φ Y g) (ha : Meet.Small l a w)
    (hp : ∀ᶠ n in l, Meet.OnPath (F.paths A y i n) (k+1) (Y n) (g n) (Z n)
      (Meet.offset P (fun j => (Y j).comp (φ j)) Z n))
    (hr : (fun n => Meet.jet raw (k+1) a n - Z n) =O[l] Meet.error a w (k+1) 2)
    (hu : Meet.jet u (k+1) a =O[l] Meet.error a w (k+1) 2)
    (hx : Tendsto x l (𝓝 0)) (hn : ∀ n, 0 ≤ w n) (hnext : (fun n => w (n+1)) =O[l] w)
    (hj : Function.Injective response) (hz : z =O[l] w)
    (hv : ∃ c > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → c * w n ≤ ‖v n‖)
    (hresp : ∀ η > (0 : ℝ), ∀ᶠ n in l, 2 * ε n ≤ w n → ‖z n - response (v n)‖ ≤ η * w n)
    (hstep : (fun n => Meet.jet φ (k+1) z n - (x (n+1) - x n)) =O[l]
      Meet.error z (fun n => w n + w (n+1)) (k+1) 2)
    (hop : op.Bounds C) (halong : ∀ᶠ n in l, op.Along (F.paths A y i n))
    (hW : HasFPowerSeriesOnBall W p Z₀ R) (hD : HasFPowerSeriesOnBall D b Z₀ R')
    (ht : Tendsto (fun n => origin (Y n)) l (𝓝 Z₀))
    (hm : Meet.Multiple l w (fun n => (q n).derivSeries - substitute p Z₀ (Y n)) g)
    (hm' : Meet.Multiple l w (fun n => (g n).derivSeries - substitute b Z₀ (Y n)) g)
    (hev : ∀ᶠ n in l, Evaluation (F.paths A y i n) (k+1) (Y n) (q n) (g n) W D) :
    Column l x w ε z v response ∧ Transport T l x w d f := by
  have col := Column.of_jet hx ha.speed hn hnext hj hz hv hresp hc.column hc.center hc.inverse
    (Nat.succ_pos k) hstep
  refine ⟨col, reg.transport A y i hk hy hs he hc ha hp hr hu ?_⟩
  have hzero : Tendsto (fun n => (F.paths A y i n).drift.actual 0) l (𝓝 0) := by
    obtain ⟨M, _, hM⟩ := (col.motion ha.speed ha.nonneg).upper
    have hmw := ha.speed.const_mul M
    rw [mul_zero] at hmw
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmw)
    filter_upwards [hM, he] with n hm₀ he₀
    change ‖(A n).g 0‖ ≤ _
    rwa [he₀.1]
  have hy' := hy.norm
  rw [norm_zero] at hy'
  have hL : Tendsto (fun n => K * |y n (i n)|) l (𝓝 0) := by
    have hcoord : Tendsto (fun n => |y n (i n)|) l (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun n => norm_le_pi_norm (y n) (i n)) hy'
    simpa only [mul_zero] using hcoord.const_mul K
  have hcurve : ∀ᶠ n in l, Curve (F.paths A y i n).v (F.paths A y i n).velocity
      (K * |y n (i n)|) :=
    (hy'.eventually_le_const reg.principal.radius).mono fun n hnr =>
      curve reg.control reg.derivative hnr (i n)
  obtain ⟨M, _, hM⟩ := fieldControl_of_coefficients hop halong hW hD hc.table ht hc.drift
    hm hm' ha.speed hzero hL hcurve hev
  exact ⟨M, hM⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
