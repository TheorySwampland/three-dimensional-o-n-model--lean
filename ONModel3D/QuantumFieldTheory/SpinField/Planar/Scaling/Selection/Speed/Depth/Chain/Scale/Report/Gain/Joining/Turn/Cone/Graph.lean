module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Difference
import Mathlib.Tactic.Positivity

/-! The stopped activity on an interior support approaches its value in the plane at an exponential rate. The target carries the same weight and time parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
open scoped Topology

open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

variable {X₀ z g o hp curve}
variable (Y : Panel X₀ z g o hp curve M P D) {t : ℝ}
    {N ℓ : ℕ} {U : Finset Site}

open Acceleration.Order (graph points Located cone cone_mono)
open Acceleration.Euclidean (seriesAt_base)
variable (c : Inputs o)
    (hu : ∀ i ≤ 3*(N/4), cone m N i 0 ⊆ ↑U)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)

include hu h₀ ha

theorem graph_error (hℓ : ℓ ≤ N/4) (hn : X.Nonempty)
    (hx : ∀ x ∈ X, x ∈ cone m N 0 ℓ) (ht : (t:ℂ) ∈ Metric.ball 0 Y.disk) :
    let V := Bundle.view X₀.F u r (q^2) X
    ‖V (Y.array (stop N) t (c,some U) ℓ) - V (Y.array full t (c,none) ℓ)‖ ≤
      4*(Bundle.weight (q^2) X)⁻¹ * Acceleration.price (P+1) Y.cost *
        Acceleration.rate (B^(a+n)) D d ^ ℓ / 2^(N/4) := by
  intro V
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℝ
    (V (Y.array (stop N) t (c,some U) ℓ) - V (Y.array full t (c,none) ℓ))
  have hh : ∀ w ∈ (region (X₀ := X₀) (r := r) m N q).high 0 ℓ,
      (f.comp V) w.1 = (f.comp V) w.2 := fun w hw => congrArg f (hw X hn hx)
  have hm : ∀ i < N/2, stop N i = full i := fun i hi => decide_eq_true (by omega)
  have hb := Acceleration.Order.difference Y.branch (f.comp V) (Y.laws h₀ ha c hu)
    (origin (hp := hp)) (Multi.substitute_zero _ _ _) hm le_rfl (by omega : ℓ+N/4 ≤ N/2) hh ht
  rw [Acceleration.Order.value_real _ _ ht,Acceleration.Order.value_real _ _ ht,
    ← Complex.ofReal_sub,Complex.norm_real,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,← map_sub] at hb
  have he₀ : f (V (Y.branch.activity (stop N) t (c,some U) ℓ) -
      V (Y.branch.activity full t (c,none) ℓ)) =
      ‖V (Y.array (stop N) t (c,some U) ℓ) - V (Y.array full t (c,none) ℓ)‖ := he
  rw [he₀,norm_norm] at hb
  have hf' : ‖f.comp V‖ ≤ (Bundle.weight (q^2) X)⁻¹ :=
    (f.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf).trans
      (Bundle.view_norm (sq_pos_of_pos (one_pos.trans_le hp.one)) X))
  have ht' := Y.branch.curve.path.patch.trial _ ht
  exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf' (by norm_num))
      (price_pos _ Y.branch.curve.path.patch.cost).le) (pow_nonneg ht'.scale.rate_pos.le _))
        (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
