module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Trajectory

/-! The complete two-sided recurrence restricts to the
translation invariant sector of the Euclidean chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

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
open Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Operations X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 700000

theorem homogeneous_trial (w : Collar X₀.F u r (r*δ/10) a) (hd : BlockDepth X₀ w M m n C P D)
    (ho : o.Covariant) (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∃ K > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ v Y,
      Trajectory X₀ z g o hp curve K (rate (B^(a+n)) D d) t v Y ∧
      v ∈ Bundle.flat Site L ∧ ∀ j, Y j ∈ Bundle.homogeneous X₀.F u r (q^2) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  obtain ⟨w₀,hb,hj,hs,hm⟩ := hd.data z.Y.J z.Y.right (z.cost X₀ _ _)
  have hl := Cluster.real X₀ g hp curve h₀ ha w (seed X₀ z g o hp.one).series
    (first X₀ z g o hp.one)
  obtain ⟨K,hK,ht⟩ := hl.flat hb hd.one hd.budget hj hs hm
    (Bundle.homogeneous_enlarge (A := q^2)) Bundle.homogeneous_closed Bundle.flat_closed
    (.of_forall (seed_homogeneous X₀ z g o ho hp.one))
    (.of_forall (Cluster.advance_homogeneous X₀ g hp curve))
  refine ⟨K,hK,?_⟩
  filter_upwards [ht T] with t h
  obtain ⟨v,Y,hv,hy,hi,he,hf,hh,hp'⟩ := h
  refine ⟨v,Y,⟨hv,hy,hi,he,fun x y => ?_⟩,hf,hh⟩
  refine hp' ((z.Y.probe y).comp (Bundle.get (fun _ => low Q Δ p) x)) ?_
  exact ((z.Y.probe y).opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg (z.Y.probe y))
      (Bundle.get_norm (F := fun _ : Site => low Q Δ p) x)).trans (z.probe y))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
