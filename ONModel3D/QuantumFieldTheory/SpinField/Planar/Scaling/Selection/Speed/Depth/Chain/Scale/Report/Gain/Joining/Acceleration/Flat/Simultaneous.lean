module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Common

/-! For a fixed allowance solve simultaneously for the covariant kernels.
The reference kernel supplies only the common linear model and the rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter Network Network.Flow
open scoped Topology Classical ENNReal NNReal
open Network.Eliminate (low)
open Calibration.High (Supply)
open Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n : ℕ} {H δ C P D σ T q : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)
    (o : Operations X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 850000

theorem simultaneous (w : Lag.Collar X₀.F u r (r*δ/10) a)
    (hd : BlockDepth X₀ w M m n C P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∃ K > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ o' : Operations X₀.F r H δ η θ C,
      o'.bound = o.bound → o'.Covariant → ∃ v Y,
      Trajectory X₀ z g o' hp curve K (rate (B^(a+n)) D d) t v Y ∧
      v ∈ Bundle.flat Site L ∧ ∀ j, Y j ∈ Bundle.homogeneous X₀.F u r (q^2) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  let ι := {o' : Operations X₀.F r H δ η θ C // o'.bound = o.bound ∧ o'.Covariant}
  let f (i : ι) := (seed X₀ z g i.val hp.one).series
  have hf (i : ι) (n : ℕ) : ‖(f i).terms n‖ ≤ (seed X₀ z g o hp.one).rate^n :=
    ((seed X₀ z g i.val hp.one).coefficient_bound n).trans_eq
      (congrArg (· ^ n) (seed_rate X₀ z g o hp.one i.property.1))
  obtain ⟨w₀,hb,hj,hs,hm⟩ := hd.data z.Y.J z.Y.right (z.cost X₀ _ _)
  have hl := Cluster.real X₀ g hp curve h₀ ha w (seed X₀ z g o hp.one).series
    (first X₀ z g o hp.one)
  obtain ⟨K,hK,ht⟩ := hl.flat_family hb hd.one hd.budget hj hs f
    (seed X₀ z g o hp.one).scale hf (fun i => first X₀ z g i.val hp.one) hm
    (Bundle.homogeneous_enlarge (A := q^2)) Bundle.homogeneous_closed Bundle.flat_closed
    (.of_forall fun t i => seed_homogeneous X₀ z g i.val i.property.2 hp.one t)
    (.of_forall (Cluster.advance_homogeneous X₀ g hp curve))
  refine ⟨K,hK,?_⟩
  filter_upwards [ht T] with t ht o' he ho
  obtain ⟨v,Y,hv,hy,hi,ha,hf,hh,hp'⟩ := ht ⟨o',he,ho⟩
  refine ⟨v,Y,⟨hv,hy,hi,ha,fun x y => ?_⟩,hf,hh⟩
  refine hp' ((z.Y.probe y).comp (Bundle.get (fun _ => low Q Δ p) x)) ?_
  exact ((z.Y.probe y).opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg (z.Y.probe y))
      (Bundle.get_norm (F := fun _ : Site => low Q Δ p) x)).trans (z.probe y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
