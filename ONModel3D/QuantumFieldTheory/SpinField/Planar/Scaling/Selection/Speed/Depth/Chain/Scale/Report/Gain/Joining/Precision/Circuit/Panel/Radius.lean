module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Actual

/-! Bound the input and layer evaluations in one neighborhood shared by every direction in the unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs BlockDepth)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

open Acceleration (stop full)
open Turn.Draw.Local (Panel)
open Precision.Seed (Rows Small along)
open Precision.Seed.Bare (Rooted)
open Acceleration.Support (Space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)


open Acceleration.Euclidean (limit_scale seed_radius same_allowance allowance_pos)
open Turn

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (direction : V → E) (curve : E → Table.Map X₀.F.Tone)
    (o : V → Program X₀.F r H δ η θ C)
    (Y : ∀ v, Panel X₀ z g (o v) hp (fun t : ℝ => curve (t • direction v)) M P D)
    (hv : ∀ v, ‖direction v‖ ≤ 1)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) {K B : ℝ}
    (hk : ∀ v, (Y v).costBound = K) (hb : ∀ v, (o v).base.bound = B)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, (Y v).Controlled t)

local notation "curve₀" => (fun v => fun t : ℝ => curve (t • direction v))
local notation "A₀" => (‖X₀.m.lift n‖ + 1)
local notation "x₀" => (fun v t m₀ c => Turn.Draw.Local.Panel.vector (Y v) m₀ t c)
local notation "X₀'" => (fun v t m₀ c => Turn.Draw.Local.Panel.array (Y v) m₀ t c)

include hv in
theorem radial {p : E → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, p (t • direction v) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with t ht v
  apply he
  rw [Metric.mem_ball,dist_zero_right,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hv v)).trans_lt
    (by simpa only [Metric.mem_ball,dist_zero_right] using ht)

include hv h₀ ha in
theorem radial_arc (n : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, ‖X₀.arc n (curve₀ v t)‖ ≤ ‖X₀.m.lift n‖ + 1 := by
  have hu : AnalyticAt ℝ (X₀.arc n) (curve 0) := by rw [h₀]; exact X₀.arc_analytic n
  have ht : Tendsto (fun x => ‖X₀.arc n (curve x)‖) (𝓝 0) (𝓝 ‖X₀.m.lift n‖) := by
    simpa only [h₀,X₀.arc_base,Function.comp_def] using
      (hu.continuousAt.tendsto.comp ha.continuousAt.tendsto).norm
  exact radial direction hv (ht.eventually_le_const (lt_add_one _))

include hv h₀ ha hk hb hc in
theorem radii :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, ∀ (c : Inputs (o v)) (m₀ : ℕ → Bool) (R : Option (Finset Site)),
      ‖(t,x₀ v t m₀ (c,R))‖ₑ <
          (Euclidean.seed X₀ z g ((o v).path c t) hp.one).series.terms.radius ∧
      ‖(t,x₀ v t m₀ (c,R))‖ₑ <
          (Euclidean.allowance X₀ ((o v).path c t) : ℝ≥0∞) ∧
      ∀ l, ‖((0:ℝ),Bundle.prepare X₀ r n (curve₀ v) t (X₀' v t m₀ (c,R) l))‖ₑ <
        (Draw.expansion g η hp).series.terms.radius := by
  by_cases hn : Nonempty V
  case neg => exact .of_forall fun _ v => (hn ⟨v⟩).elim
  obtain ⟨v₀⟩ := hn
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  have hh : Tendsto (fun t : ℝ => K*‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul K
  have h₁ : Tendsto (fun t : ℝ => max ‖t‖ (K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using ht.max hh
  have h₂ : Tendsto (fun t : ℝ => A₀ * (K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hh.const_mul A₀
  let o₀ := (o v₀).base
  filter_upwards [hc,radial_arc direction curve hv h₀ ha n,
    limit_scale h₁ (ENNReal.coe_pos.mpr (Euclidean.seed X₀ z g o₀ hp.one).cutoff_pos),
    limit_scale h₁ (ENNReal.coe_pos.mpr (allowance_pos X₀ o₀)),
    limit_scale h₂ (Draw.expansion g η hp).series.radius] with t ht' hu h₃ h₄ h₅ v c m₀ R
  have he : ((o v).path c t).bound = o₀.bound := ((o v).bound c t).trans
    ((hb v).trans (hb v₀).symm)
  have hd := (ht' v).1.disk
  have hx : ‖(t,x₀ v t m₀ (c,R))‖ₑ ≤ ENNReal.ofReal (max ‖t‖ (K*‖t‖)) := by
    rw [← ofReal_norm,Prod.norm_def,← hk v]
    exact ENNReal.ofReal_le_ofReal (max_le_max le_rfl ((Y v).branch.input_le hd _ _))
  rw [← same_allowance X₀ o₀ he] at h₄
  refine ⟨(hx.trans_lt h₃).trans_le (seed_radius X₀ z g o₀ hp.one he),
    hx.trans_lt h₄,fun l => ?_⟩
  refine lt_of_le_of_lt ?_ h₅
  rw [← ofReal_norm,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),← hk v]
  apply ENNReal.ofReal_le_ofReal
  have hs : 1 ≤ A₀ := le_add_of_nonneg_left (norm_nonneg _)
  refine (duplicate_price (X₀.arc n (curve₀ v t)) (X₀' v t m₀ (c,R)) hs (hu v) l).trans
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hs))
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (c,R)).trans
    ((Y v).branch.common_le hd m₀ l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end
