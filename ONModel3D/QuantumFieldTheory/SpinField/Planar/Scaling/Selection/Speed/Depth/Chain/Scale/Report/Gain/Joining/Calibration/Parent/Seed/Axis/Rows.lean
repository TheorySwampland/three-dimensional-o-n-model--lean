module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Row

/-! Choose one price for both physical letter rows on the whole ball of directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis

open Filter Network Network.Flow Acceleration
open scoped Topology
open Network.Eliminate (low)
open High (Supply)
open Menu (Column Signal)
open Slot (Mass scale)
open Precision.Seed
open Precision.Seed.Bare.Rooted (letterColumn letterColumn_sum)
open Precision.Chart.Child (word)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X : Supply κ Q Δ p d u η)
    {a m ℓ : ℕ} {H δ C σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X s h hw (scale X.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a)
    {Θ : Type} [Fintype Θ] {S : Step X.F u Δ σ m A Θ}
    {ρ : Group3 →* Equiv.Perm A} {Y : A → Mass X.F u}
    {U : Table.Map X.F.Tone → A → Mass X.F u}

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {direction : V → B}

open Precision.Seed.Shrink (push push_sum)
open Acceleration.Support (point unit)

set_option synthInstance.maxHeartbeats 190000 in
set_option maxHeartbeats 1600000 in
theorem columns (hv : ∀ i, ‖direction i‖ ≤ 1)
    (hz : S.Branch (Letter.Period.Magnetic.Initial.Orbit.project ρ) Y U) (hη : S.η = θ)
    (hb : S.op.base = X.F.slice X.o θ.width) (hW : s.input b = U S.op.base)
    (K : Word A m → Law A) (p₀ : Law A)
    (curve : B → Table.Map X.F.Tone) (h₀ : curve 0 = X.base) (ha : AnalyticAt ℝ curve 0) :
    let Q₀ := word ℓ S.grading S.region.small S.protect θ (s.input b)
    let J := letterColumn X z K p₀ Q₀
    let V₀ := fun i => push ℓ S.region.small S.protect θ (s.input b i)
    let W := fun v : V => fun t : ℝ => fun i => push ℓ S.region.small S.protect θ
      (U (X.F.widen η.val θ.val (curve (t • direction v))) i)
    ∃ L > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ v,
      Rows (Euclidean.source X z g) (along J) (fun _ => V₀) (fun _ => W v t)
        (rowPrice z.source J L) L t := by
  intro Q₀ J V₀ W
  let ξ := X.F.widen η.val θ.val ∘ curve
  let f := fun x : B => fun i => push ℓ S.region.small S.protect θ (U (ξ x) i)
  have hb₀ : ξ 0 = S.op.base := by
    rw [show ξ 0 = X.F.widen η.val θ.val (curve 0) from rfl,h₀,hb]
    exact X.F.slice_widen X.stable η θ hw
  have hx : AnalyticAt ℝ ξ 0 := ((X.F.widen η.val θ.val).analyticAt _).comp ha
  have hu := hz.1.comp_of_eq hx hb₀
  have hf : AnalyticAt ℝ f 0 := analyticAt_pi_iff.mpr fun i =>
    ((push ℓ S.region.small S.protect θ).analyticAt _).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => Mass X.F u) i).analyticAt _).comp hu)
  have hbase : V₀ = f 0 := by
    unfold V₀ f
    rw [hb₀,hW]
  have ht := hx.continuousAt.tendsto
  rw [hb₀] at ht
  have htot : ∀ᶠ x in 𝓝 (0:B), ∑ i, f x i =
      point θ (unit X.F ((scale X.F ℓ).val/2) (scale X.F ℓ).val {0}) := by
    filter_upwards [ht.eventually (Stationary.total hz)] with x hx'
    apply push_sum
    rw [← hη]
    exact hx'.1
  obtain ⟨L,hL,hr⟩ := bound hv hf
  refine ⟨L,hL,?_⟩
  filter_upwards [carry hv htot,hr] with t ht' hrl v
  rw [hbase]
  refine uniform_rows z.source J _ _ (fun _ => rfl) (letterColumn_sum X z K p₀ Q₀)
    hL.le (ht' v) (htot.self_of_nhds.trans (ht' v).symm) ?_
  exact fun i => ⟨(norm_le_pi_norm (f (t • direction v)) i).trans (hrl v).1,
    (norm_le_pi_norm (f 0 - f (t • direction v)) i).trans (hrl v).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis
end
