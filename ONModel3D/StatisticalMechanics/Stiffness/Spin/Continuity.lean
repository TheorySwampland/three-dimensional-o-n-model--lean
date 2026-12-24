module

public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Extension

/-! The extended density is continuous on the closed period cube away from
zero. The upper estimate uses the comparison at the limit point, and the
lower estimate uses a fixed positive floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin

open Filter Set Real
open scoped Topology

variable {f : Momentum → ℝ} {B : ℝ}

theorem Profile.extend_continuousOn (h : Profile f B) : ContinuousOn (extend f) (zone \ {0}) := by
  intro k hk
  have hz : ∀ᶠ l in 𝓝[zone \ {0}] k, l ∈ zone ∧ l ≠ 0 := self_mem_nhdsWithin
  have hc (i : Fin 3) : Tendsto (fun l : Momentum => |l i|) (𝓝[zone \ {0}] k) (𝓝 |k i|) :=
    ((continuous_apply i).abs.tendsto k).mono_left nhdsWithin_le_nhds
  refine tendsto_order.mpr ⟨fun c hc' => ?_,fun c hc' => ?_⟩
  · obtain ⟨n,hn⟩ := exists_lt_of_lt_ciSup hc'
    have hp (i : Fin 3) : 0 < max |k i| (floor n) := lt_max_of_lt_right (floor_pos n)
    let Q (l : Momentum) := ∏ i, max 1 (lift (floor n) l i / lift (floor n) k i) ^ 2
    have hQ : Tendsto Q (𝓝[zone \ {0}] k) (𝓝 1) := by
      have ht : Tendsto Q (𝓝[zone \ {0}] k)
          (𝓝 (∏ i, max 1 (lift (floor n) k i / lift (floor n) k i) ^ 2)) :=
        tendsto_finsetProd _ fun i _ => ((tendsto_const_nhds.max
          (((hc i).max tendsto_const_nhds).div_const _)).pow 2)
      simpa [lift,div_self (hp _).ne'] using ht
    have hv : Tendsto (fun l => f (lift (floor n) k) / Q l) (𝓝[zone \ {0}] k)
        (𝓝 (f (lift (floor n) k))) := by
      have ht : Tendsto (fun l => f (lift (floor n) k) / Q l) (𝓝[zone \ {0}] k)
          (𝓝 (f (lift (floor n) k) / 1)) := tendsto_const_nhds.div hQ one_ne_zero
      simpa only [div_one] using ht
    filter_upwards [hv.eventually_const_lt hn,hz] with l hl hm
    have hq : 0 < Q l := Finset.prod_pos fun i _ => by positivity
    refine hl.trans_le ((div_le_iff₀ hq).mpr ?_)
    exact (h.compare _ (lift_mem hk.1 n) _ (lift_mem hm.1 n)).trans
      (mul_le_mul_of_nonneg_right (le_ciSup (h.lift_bdd hm.1 hm.2) n) hq.le)
  · let Q (l : Momentum) := ∏ i, max 1 (|k i| / |l i|) ^ 2
    have hQ : Tendsto Q (𝓝[zone \ {0}] k) (𝓝 1) := by
      rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin 3)))]
      refine tendsto_finsetProd _ fun i _ => ?_
      by_cases hi : k i = 0
      · simp only [hi,abs_zero,zero_div,max_eq_left zero_le_one,one_pow]
        exact tendsto_const_nhds
      · have hn := abs_ne_zero.mpr hi
        have hd : Tendsto (fun l : Momentum => |k i| / |l i|) (𝓝[zone \ {0}] k)
            (𝓝 (|k i| / |k i|)) := tendsto_const_nhds.div (hc i) hn
        simpa only [div_self hn,max_self,one_pow] using
          ((tendsto_const_nhds (x := (1:ℝ))).max hd).pow 2
    have hv : Tendsto (fun l => extend f k * Q l) (𝓝[zone \ {0}] k) (𝓝 (extend f k)) := by
      simpa only [mul_one] using hQ.const_mul (extend f k)
    have hne : ∀ᶠ l in 𝓝[zone \ {0}] k, ∀ i, l i = 0 → k i = 0 := eventually_all.mpr fun i => by
      by_cases hi : k i = 0
      · exact .of_forall fun _ _ => hi
      · filter_upwards [(hc i).eventually_ne (abs_ne_zero.mpr hi)] with l hl h0
        exact absurd (by rw [h0,abs_zero]) hl
    filter_upwards [hv.eventually_lt_const hc',hz,hne] with l hl hm hn
    exact (h.extend_compare hm.1 hk.1 hm.2 hk.2 hn).trans_lt hl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spin
end
