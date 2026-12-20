module

public import ONModel3D.StatisticalMechanics.Directional.Interaction

/-! Pin a spin and retain its field at each remaining neighbor,
ising-ii/random.md, lines 95–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open scoped InnerProductSpace

variable {N : ℕ+} {U : Finset Site} {i : Site}

theorem energy_pin (hi : i ∈ U) (b : Boundary N) (σ : SpinConfiguration N) (s : Spin N) :
    energy U b (Function.update σ i s) =
      fieldSum U b i s + energy (U.erase i) (pin b i s) σ := by
  have hsel (x y : Site) : selected U b (Function.update σ i s) x y =
      selected (U.erase i) (pin b i s) σ x y := by
    by_cases h : x = i
    · subst x
      simp [selected, pin, hi]
    · simp [selected, pin, h, Function.update_of_ne]
  have he : incidentBonds U \ incidentBonds (U.erase i) =
      (incidentBonds {i}).filter (fun e => mate i e ∉ U) := by
    rw [incident_erase hi]
    ext e
    by_cases h : e ∈ incidentBonds {i}
    · have hu := incident_mono (Finset.singleton_subset_iff.mpr hi) h
      simp [h, hu]
    · simp [h]
  have ho : outside U i = (adjacent i).filter (fun x => x ∉ U) := by
    ext x
    rw [mem_outside, Finset.mem_filter]
  rw [energy, energy, ← Finset.sum_sdiff (incident_mono (Finset.erase_subset i U)), he]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun e _ => by rw [term, term, hsel, hsel])
  rw [fieldSum, ho, Finset.sum_filter, Finset.sum_filter, ← sum_incident]
  refine Finset.sum_congr rfl fun e h => ?_
  rw [term_symm _ _ _ h]
  by_cases hm : mate i e ∈ U
  · simp [hm]
  · simp [selected, hi, hm]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
