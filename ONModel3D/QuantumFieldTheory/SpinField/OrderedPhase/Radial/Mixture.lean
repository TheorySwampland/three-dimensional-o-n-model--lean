module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Association
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Strength
import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeFKG

/-! Conditional association and the amplitude marginal in
embedding/association/longitudinal.md, lines 33–38 and 50–64.
The four integrals use the same unnormalized weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Critical.AxialComparison
open scoped unitInterval

variable {V : Type} [Fintype V] (μ : Measure I) [IsProbabilityMeasure μ]
  {Z A B D : (V → I) → ℝ}

theorem positive_of_mixture {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {w F G : Ω → ℝ} (hz : BlockPartition Z)
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D)
    (hAm : Monotone A) (hBm : Monotone B) (hcmp : ∀ u, A u * B u ≤ D u)
    (hw : (∫ s, w s ∂ν) = ∫ u, Z u ∂Measure.pi fun _ => μ)
    (hF : (∫ s, w s * F s ∂ν) = ∫ u, A u * Z u ∂Measure.pi fun _ => μ)
    (hG : (∫ s, w s * G s ∂ν) = ∫ u, B u * Z u ∂Measure.pi fun _ => μ)
    (hFG : (∫ s, w s * (F s * G s) ∂ν) = ∫ u, D u * Z u ∂Measure.pi fun _ => μ) :
    Positive ν w F G := by
  rw [Positive, hw, hF, hG, hFG]
  have hn (u) := (hz.pos u).le
  refine (Critical.AmplitudeGrid.association μ hz.continuous hA hB hn hz.lattice hAm hBm).trans
    (mul_le_mul_of_nonneg_left ?_ (integral_nonneg hn))
  exact integral_mono (((hA.mul hB).mul hz.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hD.mul hz.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun u => mul_le_mul_of_nonneg_right (hcmp u) (hn u)

/-- Arbitrary finite one-site tilts are absorbed in the amplitude
partition. The list of observed coordinates may contain repetitions. -/
theorem Associated.of_marginal {N : ℕ+} {ν : Measure (V → Spin N)} {r : Spin N → ℝ}
    (hz : BlockPartition Z)
    (hm : ∀ H : (V → ℝ) → ℝ, Continuous H →
      (∫ s, H (fun i => r (s i)) ∂ν) =
        ∫ u : V → I, H (fun i => (u i).val) * Z u ∂Measure.pi fun _ => μ) :
    Associated ν r := by
  intro J _ i w hw hp A B hA hB hAm hBm
  let read (z : V → ℝ) (j : J) := z (i j)
  let a (u : V → I) (j : J) := (u (i j)).val
  let W (v : J → ℝ) := ∏ j, w j (v j)
  have hc : Continuous read := continuous_pi fun j => continuous_apply (i j)
  have ha : Continuous a := continuous_pi fun j =>
    continuous_subtypeVal.comp (continuous_apply (i j))
  have hwc : Continuous W := continuous_finsetProd _ fun j _ =>
    (hw j).comp (continuous_apply j)
  have hmem (u : V → I) : a u ∈ Set.Icc (0 : J → ℝ) 1 :=
    ⟨fun j => (u (i j)).property.1, fun j => (u (i j)).property.2⟩
  have hZ : BlockPartition (fun u => Z u * W (a u)) :=
    blockPartition_mul_weights hz i (fun j t => w j t.val)
      (fun j => (hw j).comp continuous_subtypeVal) (fun j t => hp j _ t.property)
  have ht (H : (J → ℝ) → ℝ) (hH : Continuous H) :
      (∫ s, W (values r i s) * H (values r i s) ∂ν) =
        ∫ u, H (a u) * (Z u * W (a u)) ∂Measure.pi fun _ => μ := by
    refine (hm (fun z => W (read z) * H (read z)) ((hwc.mul hH).comp hc)).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change W (a u) * H (a u) * Z u = H (a u) * (Z u * W (a u))
    rw [mul_assoc, mul_comm (W _), mul_assoc]
  refine positive_of_mixture μ hZ (hA.comp ha) (hB.comp ha)
    ((hA.mul hB).comp ha) (fun u v huv => hAm (hmem u) (hmem v) (fun j => huv (i j)))
    (fun u v huv => hBm (hmem u) (hmem v) (fun j => huv (i j))) (fun _ => le_rfl)
    ?_ (ht A hA) (ht B hB) (ht (A * B) (hA.mul hB))
  simpa only [mul_one, one_mul] using ht (fun _ => 1) continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
