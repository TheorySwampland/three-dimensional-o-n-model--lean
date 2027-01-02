module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Direction.Tag

/-! Choose one panel per direction with identical cost and disk, then shrink the real interval just once for the chosen label budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction

open Filter Acceleration Network Network.Flow
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Column Signal)
open Acceleration.Bundle (Activity Sheet)
open Lag (Collar)
open scoped Classical Topology NNReal ENNReal

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    (X₀ : Supply κ Q Δ p d u η)
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : V → B) (curve : B → Table.Map X₀.F.Tone)
    (o : V → Operations X₀.F r H δ η θ C)

local notation "F₀" => Sheet Site (low Q Δ p)
local notation "E₀" => Activity X₀.F u r
local notation "I₀" => Unit × Option (Finset Site)
local notation "path" => fun (v : V) (t : ℝ) => curve (t • e v)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

open Acceleration.Support (Space)
open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted

variable {K : ℝ} (I : V → Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (J : A → (low Q Δ p) →L[ℝ] Space X₀.F (r/2) r {0})
    (U : A → Space X₀.F (r/2) r {0})
    (W : V → ℝ → A → Space X₀.F (r/2) r {0}) (K₁ K₂ : ℝ)

local notation "L" => allowance θ (K₁+K₂)
local notation "op" => fun v : V => Precision.Seed.Bare.Rooted.system (I v) C L g.geometry.positive.le
local notation "trial" => fun v : V => Euclidean.constant (op v)

variable [Nonempty V] (w : Collar X₀.F u r (r*δ/10) a)
    (hd : BlockDepth X₀ w M m n C P D)
    (hD : Ready X₀ z w n P D) (he : ∀ v, ‖e v‖ ≤ 1)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (rows : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, Precision.Seed.Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => U) (fun _ => W v t) K₁ K₂ t)

include hd hD he h₀ ha rows in
set_option maxHeartbeats 2600000 in
theorem trajectory :
    ∃ Y : ∀ v, Panel X₀ z g (trial v) hp (path v) M P D,
      (∃ cost disk : ℝ, 0 < cost ∧ 0 < disk ∧
        ∀ v, (Y v).costBound = cost ∧ (Y v).disk = disk) ∧
      ∀ α : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, (Y v).Controlled t ∧
        TaggedAt X₀ z g hp (I v) (path v) J U (W v) K₁ K₂ α (Y v) () t ∧
        ∀ N R, StoppedAt X₀ z g hp (I v) (path v) J U (W v) K₁ K₂ α (Y v) () N R t := by
  let v₀ : V := Classical.arbitrary V
  have hK (v : V) : (op v).bound = ceiling θ K C L := rfl
  obtain ⟨Y,c,s₀,_,hy,hY⟩ := choose X₀ z g hp e curve op w hd hD he h₀ ha v₀ hK
  let k₀ := Scalar.Common.size (P+1) c
  have hk (v : V) : (Y v).costBound = k₀ := congrArg (Scalar.Common.size (P+1)) (hy v).1
  have hc := controlled (e := e) (curve := curve) (o := op) Y hk hY
  have hu := Precision.Circuit.Panel.uniform_actual e curve trial Y he h₀ ha hk hK hc
  refine ⟨Y,⟨k₀,s₀,(Y v₀).cost_pos.trans_eq (hk v₀),
    (Y v₀).branch.positive.trans_eq (hy v₀).2.1,fun v => ⟨hk v,(hy v).2.1⟩⟩,fun α => ?_⟩
  filter_upwards [hc,hu,rows,
    Precision.Seed.small A (Start.factor (ceiling θ K C L) (θ.val-η.val)) (max 1 k₀) α]
    with t ht hm hq hs v
  rw [← hk v] at hs
  exact ⟨ht v,labelled X₀ z g hp e curve I J U W K₁ K₂ v t α (Y v) (ht v) ((hm v).2 ()) (hq v) hs,
    fun N R => ⟨rfl,(hm v).1 () R N,hq v,hs⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction
end
