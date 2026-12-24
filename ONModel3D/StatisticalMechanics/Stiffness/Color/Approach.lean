module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Free
public import ONModel3D.StatisticalMechanics.ExternalField.Result

/-! Every selected state is a limit of free laws of finite regions in positive
fields. At zero field the field strength tends to zero along the same filter,
continuity/scalar-variance/potential.md, section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ExternalField (freeLaw selectedState selectsPhases)
open Frozen (IsSelectedState)
open scoped Topology

variable {N : ℕ+} {β H : ℝ} {e : Spin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Free regions with positive fields which approach a selected state. The
pairs are the field strength and the region. -/
theorem exists_approach (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsSelectedState β e H ν) :
    ∃ l : Filter (ℝ × Finset Site), l.NeBot ∧ Tendsto Prod.fst l (𝓝 H) ∧
      (∀ᶠ p in l, 0 < p.1) ∧ Tendsto Prod.snd l atTop ∧
        Tendsto (fun p => freeLaw β e p.1 p.2) l (𝓝 ν) := by
  have hs := selectsPhases hN
  have hfree (h : ℝ) (hh : 0 < h) :
      Tendsto (freeLaw β e h) atTop (𝓝 (selectedState N β e h)) :=
    ExternalField.isFieldFreeLimit_iff.mp (hs.free β hβ e h hh)
  rcases hν.strength.eq_or_lt with h0 | hH
  · subst h0
    have he : ν = selectedState N β e 0 := (hs.zero β hβ e ν).mp
      ⟨hν.stationary, ExternalField.isFieldGibbs_zero.mp hν.gibbs, hν.mean rfl⟩
    have hlim : Tendsto (fun h : ℝ => selectedState N β e h) (𝓝[>] 0) (𝓝 ν) := by
      rw [he]
      have hc : Tendsto (fun h : ℝ => (β, e, h)) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.2.2}] (β, e, 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
            (tendsto_id.mono_left nhdsWithin_le_nhds)))
        · filter_upwards [self_mem_nhdsWithin] with h hh
          exact le_of_lt hh
      exact (hs.removal β hβ e).tendsto.comp hc
    have hcl : MapClusterPt ν ((𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter (Finset Site)))
        (fun p => freeLaw β e p.1 p.2) := by
      rw [mapClusterPt_iff_frequently]
      intro s hsν hn
      obtain ⟨t, hts, ht, hνt⟩ := mem_nhds_iff.mp hsν
      obtain ⟨h, h1, h2, h3⟩ := (hn.curry.and ((hlim.eventually (ht.mem_nhds hνt)).and
        self_mem_nhdsWithin)).exists
      obtain ⟨Λ, h4, h5⟩ := (h1.and ((hfree h h3).eventually (ht.mem_nhds h2))).exists
      exact h4 (hts h5)
    obtain ⟨U, hU, hc⟩ := mapClusterPt_iff_ultrafilter.mp hcl
    refine ⟨U, inferInstance, (tendsto_fst.mono_left hU).mono_right nhdsWithin_le_nhds, ?_,
      tendsto_snd.mono_left hU, hc⟩
    exact (tendsto_fst.mono_left hU).eventually self_mem_nhdsWithin
  · have he : ν = selectedState N β e H :=
      (hs.positive β hβ e H hH ν).mp ⟨hν.stationary, hν.gibbs⟩
    refine ⟨map (fun Λ => (H, Λ)) atTop, inferInstance, ?_, ?_, ?_, ?_⟩
    · exact tendsto_map'_iff.mpr tendsto_const_nhds
    · exact eventually_map.mpr (Eventually.of_forall fun _ => hH)
    · exact tendsto_map'_iff.mpr tendsto_id
    · rw [he]
      exact tendsto_map'_iff.mpr (hfree H hH)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
