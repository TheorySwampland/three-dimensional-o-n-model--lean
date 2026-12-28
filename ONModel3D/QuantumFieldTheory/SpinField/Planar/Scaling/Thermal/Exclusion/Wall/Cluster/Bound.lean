module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Clip

/-! The high orders of both ring series require only single-box
estimates of bounded order. The marked series uses one additional
free-box first moment, at the near source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (prediction)
open Prediction (front One)
open scoped Topology

/-- The near source is invisible to the vacuum at criticality, while
its prediction in the free fourfold box has bounded first moment. -/
structure Source {Ω ι : Type*} (l : Filter ι) (B K : ℕ) (n : ι → ℕ)
    (f : ι → Frame Ω) : Prop where
  single : Tendsto (fun i => ∫ σ, (f i).pair.X σ ∂vacuum) l (𝓝 0)
  bounded : ∃ M : ℝ, ∀ᶠ i in l, prediction (f i).pair.X (front B K (n i)) ≤ M

variable {Ω ι : Type*} {l : Filter ι} {B K J k : ℕ} {n : ι → ℕ} {T : ℕ → ℝ}
  {f : ι → Frame Ω} {a E H U : ℝ}

theorem Source.lattice (h : Source l B K n f)
    (hB : 8 < B) (hK : 256 ≤ K) (hn : Tendsto n l atTop)
    (ht : Current.BoundedTwist) (hg : ∀ᶠ i in l, Geometry (f i).pair B K (n i))
    (hJ : 0 < J) (ha : 0 < a) (he : Thermal.Dose.Forest.exponent a J < 3)
    (hE : 0 ≤ E) (hk : 0 < k)
    (hlow : ∀ᶠ i in l, Thermal.Dose.Cumulant.Low (XY.freeState betaChi) T 1 (n i) J a E)
    (hl : ∀ᶠ i in l, Thermal.Dose.Prediction.Local (XY.freeState betaChi) T 1 (n i) J k a H)
    (hs : ∀ᶠ i in l, Thermal.Dose.Prediction.Single (XY.freeState betaChi) T 1 (n i) J a U)
    (ho : One l T n) : Nonempty (Lattice l B K T n f) := by
  obtain ⟨C,hC,hp⟩ := Prediction.pin ht
  obtain ⟨M,hM⟩ := h.bounded
  let A : ℝ := 64 * k
  have hA : 1 ≤ A := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    unfold A
    linarith
  obtain ⟨η,hη,hw,h₁,h₂⟩ := Cluster.choose hB hK A J
  let D := max 1 (max (C * H) U)
  have hD : 1 ≤ D := le_max_left ..
  have hc : C * H ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hu : U ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let L := max 1 M
  refine ⟨⟨J, a, Cluster.totalCost k η a C L D E, hJ, ha, Cluster.totalCost_pos hD, he,
    ?_, ?_, h.single, ?_⟩⟩
  · filter_upwards [hg, hlow, hl, hs] with i hi h₀ hl' hs'
    exact Cluster.pointwise hi (Prediction.one_local _ (show 1 ≤ L from le_max_left ..))
      (by simp) hJ ha.le hC hp hD hc hu hE h₀ hl' hs' hk hA le_rfl hη hw h₁ h₂
  · have hb := h.single.abs
    rw [abs_zero] at hb
    filter_upwards [hg, hM, hlow, hl, hs, hb.eventually_le_const zero_lt_one]
      with i hi hi' h₀ hl' hs' hx
    exact Cluster.pointwise hi (Prediction.front_local hi (hi'.trans (le_max_right ..)))
      hx hJ ha.le hC hp hD hc hu hE h₀ hl' hs' hk hA le_rfl hη hw h₁ h₂
  · intro m δ hδ ε hε
    exact ⟨0,le_rfl,ho.separated hB hK hn ht hg hM h.single J m δ hδ ε hε⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
