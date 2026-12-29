module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Lower

/-! A strict exterior norm bound leaves room for a small radial shift.
A projection onto the eighth-radius exterior preserves every pairing
used during the shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter
open scoped InnerProductSpace Topology

theorem near {Q : FieldLaw 2} {Δ B : ℝ} {w : Magnetic Q} (hs : Scales Q Δ)
    (hB : ‖Outer.predict (1/4) w‖ < B) :
    ∃ r : ℝ, 1/8 < r ∧ r < 1/4 ∧ Tested w r B := by
  let v := Outer.predict (1/8) w
  let b := ‖Outer.predict (1/4) w‖
  let s : ℕ → Spacing := fun i => ⟨1+1/((i:ℝ)+1),show (0:ℝ) < _ by positivity⟩
  have hs' (i : ℕ) : 1 < (s i).val := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto (fun i => (s i).val) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hi {r : ℝ} (hr : 1/8 ≤ r) (Y : Test) (hy : Outside r Y) :
      ⟪v,probe Q Y⟫_ℝ = ⟪w,probe Q Y⟫_ℝ := by
    refine Outer.inner (Outer.mem ?_)
    exact fun ω η he => hy ω η (fun g hg => he g fun x hx => hg x (hx.trans hr))
  have hh : Tendsto (fun i => action hs (reciprocalScale (s i)) v) atTop (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨Y,_,hy⟩ := Barrier.approximate w (1/8) (show 0 < ε/3 by positivity)
    have he := Outer.at_probe hs (s := s) (fun i => (hs' i).le) ht Y
    filter_upwards [Metric.tendsto_nhds.mp he (ε/3) (by positivity)] with i hii
    let L := action hs (reciprocalScale (s i))
    let u := probe Q Y
    have hx : dist v u < ε/3 := by rw [dist_eq_norm]; exact hy
    have hd := dist_triangle4 (L v) (L u) u v
    rw [LinearIsometry.dist_map,dist_comm u v] at hd
    change dist (L u) u < ε/3 at hii
    exact hd.trans_lt (by linarith only [hx,hii])
  obtain ⟨i,hi',hj⟩ := ((ht.eventually_lt_const one_lt_two).and
    (Metric.tendsto_nhds.mp hh (B-b) (sub_pos.mpr hB))).exists
  let r := (1/4)/(s i).val
  have hr : 1/8 < r := (lt_div_iff₀ (s i).property).mpr (by linarith only [hi'])
  have hr' : r < 1/4 := (div_lt_iff₀ (s i).property).mpr (by linarith only [hs' i])
  refine ⟨r,hr,hr',?_⟩
  have hu : Tested v (1/4) b := Tested.of_outer le_rfl fun Y hY =>
    (hi (by norm_num) Y hY).trans (Outer.inner (Outer.mem hY)).symm
  rw [dist_eq_norm] at hj
  have hd := (Outer.retreat hs (s i) hu).close hj.le
  rw [show b + (B-b) = B by ring] at hd
  intro Y hY
  rw [← hi hr.le Y hY]
  exact hd Y hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
