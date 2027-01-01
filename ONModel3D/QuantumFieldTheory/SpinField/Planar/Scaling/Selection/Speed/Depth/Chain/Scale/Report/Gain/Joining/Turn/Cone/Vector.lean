module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Input
import Mathlib.Tactic.Positivity

/-! Use one bounded low-band observation at an interior site to obtain convergence in the norm of the correction vector. -/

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

theorem vector_error {x : Site} (hx : x ∈ cone m N 0 0)
    (ht : (t:ℂ) ∈ Metric.ball 0 Y.disk) :
    ‖Y.vector (stop N) t (c,some U) x - Y.vector full t (c,none) x‖ ≤ Y.costBound / 2^(N/4) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℝ
    (Y.vector (stop N) t (c,some U) x - Y.vector full t (c,none) x)
  let V := Bundle.get (fun _ : Site => L) x
  have hh : ∀ w ∈ (region (X₀ := X₀) (r := r) m N q).low 0 0,
      (f.comp V) w.1 = (f.comp V) w.2 := fun w hw => congrArg f (hw x hx)
  have hm : ∀ i < N/2, stop N i = full i := fun i hi => decide_eq_true (by omega)
  have hb := Acceleration.Order.tilt_difference Y.branch (Y.laws h₀ ha c hu)
    (origin (hp := hp)) (Multi.substitute_zero _ _ _) hm le_rfl (by omega) (f.comp V) hh ht
  rw [Acceleration.Order.real_tilt _ ht,Acceleration.Order.real_tilt _ ht,← Complex.ofReal_sub,
    Complex.norm_real,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_sub] at hb
  have he₀ : f (V (Y.branch.input (stop N) t (c,some U)) - V (Y.branch.input full t (c,none))) =
      ‖Y.vector (stop N) t (c,some U) x - Y.vector full t (c,none) x‖ := he
  rw [he₀,norm_norm] at hb
  have hf' : ‖f.comp V‖ ≤ 1 :=
    (f.opNorm_comp_le V).trans ((mul_le_of_le_one_left (norm_nonneg V) hf).trans (Bundle.get_norm _))
  exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right zero_le_two hf') (price_pos _ Y.branch.curve.path.patch.cost).le)
      (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
