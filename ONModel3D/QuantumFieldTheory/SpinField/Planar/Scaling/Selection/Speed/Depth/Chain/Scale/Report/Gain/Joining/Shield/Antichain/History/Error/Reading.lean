module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Error.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Requests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Trial

/-! Read the measured antichain in the original trial, including its positive denominator. All later kernels, the measured letters and the reader may vary with the outer rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite

open Finset MeasureTheory
open UniqueCFT.Report (Law splice)
open Recovery.Letter (Word)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B : Type} {m s N : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}

open Network Network.Flow Filter
open Translation.Reversal.Origin (difference pinError)
open StatisticalMechanics (eventually_subset_box)
open scoped Topology
variable [Fintype B] [Nonempty B]
    {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {κ χ y ε : ℝ} {F : Frame α} {a : ℕ} {u r H δ : ℝ} {R : ℕ → ℕ}
    (C : ℕ → Course F B m a u r H δ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : ∀ j : ℕ, ContinuousMultilinearMap ℝ (fun _ : ↥(box (R j)) => E) ℝ)
    (G : ∀ j : ℕ, ↥(box (R j)) → B → E)

open Critical Carrier Reference
open Translation (Tilt Positive)
open Precision.Chart (represents exposed)
open Experiment.Reading (regroup)
variable [MeasurableSpace B] [MeasurableSingletonClass B]
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {Z : Balance.Book (Word B m) U} (t : Balance.Track B ρ J b Z)
    (P : ℕ → Reference.Sensor (Field 2) B) (ν : ProbabilityMeasure (Field 2))
    (T : ℕ → Tilt (Word B m)) {δ₀ D τ : ℝ}
    (hd : ∀ j, (T j).Disk δ₀ D) (ht : |τ| < δ₀)
    (W : ∀ j : ℕ, ↥(box (R j)) → Word B m → E)
local notation "L₀" => fun j => charts (T j) (R j) j

include t in
set_option maxHeartbeats 1400000 in
theorem marked_error (hr : Tendsto R atTop atTop) (hy : 0 ≤ y)
    (hχ : χ ≤ 1) (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w x, κ ≤ (ρ.kernel w).mass x)
    (hz : ∀ᶠ j in atTop, (T j).zone ⊆ box (R j))
    (hpos : ∀ᶠ j in atTop, Positive (T j) τ)
    (he : ∀ᶠ j in atTop, (T j).base = (regroup (P j) m).draw ν)
    (hR : ∀ᶠ j in atTop, represents (O j) ρ.kernel (W j)
      (fun i => Precision.Chart.price (T j) τ i.val) (G j))
    (hx : ∀ᶠ j in atTop, ∀ x : ↥(box (R j)) → Word B m,
      O j (fun i => W j i (x i)) = exposed (T j) τ (box (R j)) x)
    (hp : ∀ p, Tendsto (fun j => pinError (C j) (O j) (G j) s p) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ {A : Finset ((L₀) j).Index}, ∀ ha : ∀ i ∈ A, ∃ z, i = Sum.inr z,
      (A : Set ((L₀) j).Index).Pairwise (fun x y => Disjoint (below ((L₀) j) x) (below ((L₀) j) y)) →
      Stationary.Interior A s → ∀ K : Rules B m,
      ∀ f : (↥A → B) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
        y * |markedValue ν (regroup (P j) m) ρ.kernel K (chartPrice (hd j) ht (R j) j)
          (f ∘ stops A ha) -
          (C j).source (box (R j)) (central K ha f) /
            (C j).source (box (R j)) (fun _ => 1)| ≤
              (Stationary.mean (P j) ν ρ.kernel A f)^χ := by
  have hl := relative_limit (μ := ν.toMeasure) (κ := κ) C O G hr hy zero_lt_one hχ hp
  filter_upwards [hl,hz,hpos,he,hR,hx] with j hj hZ hP hE h₁ h₂
  intro A ha hA hi K f hf
  have hq := TreeLaw.base (P j) ν Experiment.Layout.forest_separate t ha hA hκ hu hk
  have h₀ := hj hq ha hA hi K f hf
  rw [one_mul] at h₀
  rw [local_ratio K ha (interior_chart hZ _) ρ.kernel (O j) (W j) (G j) hP
    subset_union_left subset_union_right hE h₁ h₂ (fun _ => rfl),Stationary.mean,hq.table]
  exact h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Finite
end
