module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.MeanExpansion

/-! Fourth-order coefficients of the squared second difference with weights
13 along the axis and 15 across it, on the three invariants of
summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter
open scoped Topology

/-- The squared difference of the isotropic term. -/
def radialGap (h : ℝ) : ℝ :=
  169 * (1 / √(1 + (4*h+4*h^2))^5 + 1 / √(1 + (-4*h+4*h^2))^5) + 8634 +
    900 * (1 / √(1 + 4*h^2)^5) + 1800 * (1 / √(1 + 2*h^2)^5) +
    1560 * (1 / √(1 + (2*h+2*h^2))^5 + 1 / √(1 + (-2*h+2*h^2))^5) -
    2236 * (1 / √(1 + (2*h+h^2))^5 + 1 / √(1 + (-2*h+h^2))^5) -
    10320 * (1 / √(1 + h^2)^5)

/-- The squared difference of the quartic term, divided by the square of the step. -/
def pairGap (h : ℝ) : ℝ :=
  3600 * (1 / √(1 + 4*h^2)^9) + (3600 + 1800*h^2) * (1 / √(1 + 2*h^2)^9) +
    1560 * ((1+h)^2 * (1 / √(1 + (2*h+2*h^2))^9) + (1-h)^2 * (1 / √(1 + (-2*h+2*h^2))^9)) -
    10320 * (1 / √(1 + h^2)^9)

theorem radialGap_limit : Tendsto (fun h => radialGap h / h^4) (𝓝[≠] 0) (𝓝 128520) := by
  obtain ⟨a,ha,ha0,ea⟩ := expand_five (p := fun h => 4*h+4*h^2) (by fun_prop) (by norm_num)
  obtain ⟨b,hb,hb0,eb⟩ := expand_five (p := fun h => -4*h+4*h^2) (by fun_prop) (by norm_num)
  obtain ⟨c,hc,hc0,ec⟩ := expand_five (p := fun h => 4*h^2) (by fun_prop) (by norm_num)
  obtain ⟨d,hd,hd0,ed⟩ := expand_five (p := fun h => 2*h^2) (by fun_prop) (by norm_num)
  obtain ⟨e,he,he0,ee⟩ := expand_five (p := fun h => 2*h+2*h^2) (by fun_prop) (by norm_num)
  obtain ⟨f,hf,hf0,ef⟩ := expand_five (p := fun h => -2*h+2*h^2) (by fun_prop) (by norm_num)
  obtain ⟨g,hg,hg0,eg⟩ := expand_five (p := fun h => 2*h+h^2) (by fun_prop) (by norm_num)
  obtain ⟨k,hk,hk0,ek⟩ := expand_five (p := fun h => -2*h+h^2) (by fun_prop) (by norm_num)
  obtain ⟨l,hl,hl0,el⟩ := expand_five (p := fun h => h^2) (by fun_prop) (by norm_num)
  let G (h : ℝ) : ℝ := 128520 + 5737725*h^2 + 54986085/16*h^4 +
    169*((4+4*h)^4*a h + (-4+4*h)^4*b h) + 900*(4*h)^4*c h + 1800*(2*h)^4*d h +
    1560*((2+2*h)^4*e h + (-2+2*h)^4*f h) - 2236*((2+h)^4*g h + (-2+h)^4*k h) - 10320*h^4*l h
  have hG : ContinuousAt G 0 := by
    unfold G
    fun_prop
  have h0 : G 0 = 128520 := by simp [G,ha0,hb0,he0,hf0,hg0,hk0]
  rw [ContinuousAt,h0] at hG
  refine (hG.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ea,nhdsWithin_le_nhds eb,
    nhdsWithin_le_nhds ec,nhdsWithin_le_nhds ed,nhdsWithin_le_nhds ee,nhdsWithin_le_nhds ef,
    nhdsWithin_le_nhds eg,nhdsWithin_le_nhds ek,nhdsWithin_le_nhds el]
    with h hh ea eb ec ed ee ef eg ek el
  have hh : h ≠ 0 := hh
  rw [eq_div_iff (pow_ne_zero 4 hh),radialGap,ea,eb,ec,ed,ee,ef,eg,ek,el]
  simp only [G]
  ring

theorem pairGap_limit : Tendsto (fun h => pairGap h / h^2) (𝓝[≠] 0) (𝓝 24360) := by
  obtain ⟨c,hc,hc0,ec⟩ := expand_nine (p := fun h => 4*h^2) (by fun_prop) (by norm_num)
  obtain ⟨d,hd,hd0,ed⟩ := expand_nine (p := fun h => 2*h^2) (by fun_prop) (by norm_num)
  obtain ⟨e,he,he0,ee⟩ := expand_nine (p := fun h => 2*h+2*h^2) (by fun_prop) (by norm_num)
  obtain ⟨f,hf,hf0,ef⟩ := expand_nine (p := fun h => -2*h+2*h^2) (by fun_prop) (by norm_num)
  obtain ⟨l,hl,hl0,el⟩ := expand_nine (p := fun h => h^2) (by fun_prop) (by norm_num)
  let G (h : ℝ) : ℝ := 24360 + 1645650*h^2 + 243540*h^4 + 3600*(4*h)^2*c h +
    (3600+1800*h^2)*(2*h)^2*d h + 1560*((1+h)^2*(2+2*h)^2*e h + (1-h)^2*(-2+2*h)^2*f h) -
    10320*h^2*l h
  have hG : ContinuousAt G 0 := by
    unfold G
    fun_prop
  have h0 : G 0 = 24360 := by simp [G,he0,hf0]
  rw [ContinuousAt,h0] at hG
  refine (hG.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ec,nhdsWithin_le_nhds ed,
    nhdsWithin_le_nhds ee,nhdsWithin_le_nhds ef,nhdsWithin_le_nhds el] with h hh ec ed ee ef el
  have hh : h ≠ 0 := hh
  rw [eq_div_iff (pow_ne_zero 2 hh),pairGap,ec,ed,ee,ef,el]
  simp only [G]
  ring

/-- Positivity of the squared difference passes to its leading coefficient. -/
theorem gap_nonneg {u v w : ℝ}
    (h : ∀ᶠ h in 𝓝[≠] (0:ℝ), 0 ≤ u * radialGap h + v * (h^2 * pairGap h) +
      w * (h^4 * (1800 / √(1 + 2*h^2)^11))) :
    0 ≤ 1071*u + 203*v + 15*w := by
  have h3 : Tendsto (fun h : ℝ => 1800 / √(1 + 2*h^2)^11) (𝓝[≠] 0) (𝓝 1800) := by
    have hc : ContinuousAt (fun h : ℝ => 1800 / √(1 + 2*h^2)^11) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    simpa [ContinuousAt] using hc.mono_left nhdsWithin_le_nhds
  have ht := ((radialGap_limit.const_mul u).add (pairGap_limit.const_mul v)).add (h3.const_mul w)
  have := ge_of_tendsto ht (by
    filter_upwards [h,self_mem_nhdsWithin] with h hp hh
    have hh : h ≠ 0 := hh
    refine (div_nonneg hp (by positivity : 0 ≤ h^4)).trans_eq ?_
    field_simp)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
