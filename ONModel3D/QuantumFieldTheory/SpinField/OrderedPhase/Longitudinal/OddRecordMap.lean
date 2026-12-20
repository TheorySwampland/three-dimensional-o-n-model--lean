module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordMap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddReading

/-! Odd parts of the two response comparisons in longitudinal-zero/short.md,
lines 30–48 and 58–79. Only the base reading and a perturbation in the
chosen single direction are used at each degree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField
open scoped Topology

variable {N : ℕ+} {β : ℝ} {x y : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {F G U V : Spin N → ℝ}

theorem HasWave.odd_mem_singleton (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y)
    (hF : DegreeLE 4 F) (hG : DegreeLE 4 G) (hs : W F ∈ Submodule.span ℝ {W G}) :
    W (oddPart y F) ∈ Submodule.span ℝ {W (oddPart y G)} := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hs
  have he := hw.odd_eq hν hN hβ hxy (F := c • G) (hG.smul c) hF
    ((map_smul W c G).trans hc)
  rw [map_smul, map_smul] at he
  exact Submodule.mem_span_singleton.mpr ⟨c, he⟩

theorem HasWave.odd_companion_mem (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 3 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y)
    (hU : DegreeLE 1 U) (hV : DegreeLE 1 V) (k : Fin 4) (M : Submodule ℝ (SpinSpace (width N)))
    (hu : W (oddPart y U) ∈ M) (hv : W (oddPart y V) ∈ M)
    (hk : W (oddPart y (U ^ k.val)) ∈ M)
    (hbase : W (Sparse.weightedProduct (cubicReading U base) V
      (readingRatio ν V (cubicReading U base))) ∈ Submodule.span ℝ {W (cubicReading U base)})
    (ht : ∀ᶠ t : ℝ in 𝓝[>] 0, IsRecordResponse (cubic (base + t • Pi.single k 1)) →
      let a := base + t • Pi.single k 1
      W (Sparse.weightedProduct (cubicReading U a) V (readingRatio ν V (cubicReading U a))) ∈
        Submodule.span ℝ {W (cubicReading U a)}) :
    W (oddPart y (V * U ^ k.val)) ∈ M := by
  let L := W.comp (oddPart y)
  let S := signalMap L U
  let T := companionMap ν L hU.isPolynomial.continuous hV.isPolynomial.continuous
  have ho (a : Fin 4 → ℝ) (ha :
      W (Sparse.weightedProduct (cubicReading U a) V (readingRatio ν V (cubicReading U a))) ∈
        Submodule.span ℝ {W (cubicReading U a)}) : T a ∈ Submodule.span ℝ {S a} := by
    dsimp only [T, S]
    rw [companionMap_apply, signalMap_apply]
    have hdeg := degree_cubicReading hU a
    exact hw.odd_mem_singleton hν hN hβ hxy
      (hV.mul (hdeg.sub (DegreeLE.const _))) (hdeg.mono (by decide)) ha
  have hS : S base ∈ M := by
    have hc : oddPart y (fun _ => (1 : ℝ)/2) = 0 := by
      funext s
      rw [oddPart_apply, sub_self, mul_zero, Pi.zero_apply]
    simp only [S, signalMap_apply, cubicReading_base, L, LinearMap.comp_apply,
      map_add, map_smul, hc, map_zero, zero_add]
    exact M.smul_mem _ hu
  have hsingle : S (Pi.single k 1) ∈ M := by
    rw [show S = signalMap L U from rfl, signalMap_single]
    exact hk
  have hm := mem_of_span_perturb S T k M hS hsingle (ho base hbase)
    (ht.mono fun t h ht' => ho _ (h ht'))
  unfold T at hm
  rw [companionMap_single] at hm
  exact (M.sub_mem_iff_left (M.smul_mem _ (show L V ∈ M from hv))).mp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
