module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Lower

/-! Transfer the adjacent score to the unit shell by dilating each witness.
Only the exterior component of the target has to vary continuously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Adjacent

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
  {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {r a B d : ℝ}

variable {Δ : ℝ} {s : ℕ → Spacing}

theorem dilate (hs : Scales Q Δ) (hle : ∀ i, 1 ≤ (s i).val)
    (ht : Tendsto (fun i => (s i).val) atTop (𝓝 1)) :
    Tendsto (fun i => action hs (s i) (Outer.predict (1/8) w)) atTop
      (𝓝 (Outer.predict (1/8) w)) := by
  let v := Outer.predict (1/8) w
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨Y,_,hy⟩ := Barrier.approximate w (1/8) (show 0 < ε/3 by positivity)
  have he := Outer.at_probe hs hle ht Y
  filter_upwards [Metric.tendsto_nhds.mp he (ε/3) (by positivity)] with i hii
  let L := action hs (s i)
  let G := probe Q Y
  have hx : dist v G < ε/3 := by rw [dist_eq_norm]; exact hy
  have hi : L (action hs (reciprocalScale (s i)) G) = G := by
    unfold L G
    rw [action_probe,action_probe,← resize_mul,
      show Dilation.mesh (reciprocalScale (s i)) (s i) = ⟨1,one_pos⟩ from
        Subtype.ext (inv_mul_cancel₀ (s i).property.ne'),resize_one]
  have hd := dist_triangle4 (L v) (L G) G v
  have hh : dist (L G) G < ε/3 := by
    conv_lhs => rhs; rw [← hi]
    rw [LinearIsometry.dist_map,dist_comm]
    exact hii
  rw [LinearIsometry.dist_map,dist_comm G v] at hd
  exact hd.trans_lt (by linarith only [hx,hh])

theorem transfer (hs : Scales Q Δ) (t : Spacing) (ht : t.val < 4/3) :
    ‖Collar.project t.val⁻¹ w‖^2 ≤
      ‖Collar.project 1 (action hs t (Outer.predict (1/8) w))‖^2 := by
  let z := Collar.project t.val⁻¹ w
  let v := Outer.predict (1/8) w
  have hg : Germ 1 (action hs t z) := by
    have hm := Collar.move hs t (Collar.germ t.val⁻¹ w)
    rwa [mul_inv_cancel₀ t.property.ne'] at hm
  have ha : 1/8 ≤ t.val⁻¹/4 := by
    have hh : (1:ℝ)/2 < t.val⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) t.property]
      norm_num
      linarith only [ht]
    linarith only [hh]
  have hh : ⟪action hs t v,action hs t z⟫_ℝ = ‖z‖^2 := by
    rw [LinearIsometry.inner_map_map,Outer.inner (Outer.germ (Collar.germ _ w) ha),
      ← Collar.inner (Collar.germ _ w),real_inner_self_eq_norm_sq]
  have hq := Collar.score (v := action hs t v) hg
  rw [hh,LinearIsometry.norm_map] at hq
  exact (show ‖z‖^2 = 2 * ‖z‖^2 - ‖z‖^2 by ring).trans_le hq

theorem unit (hs : Scales Q Δ)
    (h : ∀ r : ℝ, 3/16 < r → r < 1/4 →
      ‖Outer.predict (1/4) w‖^2 ≤ ‖Collar.project (4*r) w‖^2) :
    Germ 1 (Outer.predict (1/4) w) := by
  let t : ℕ → Spacing := fun i => ⟨1+1/((i:ℝ)+1),show (0:ℝ) < _ by positivity⟩
  have ht (i : ℕ) : 1 < (t i).val := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto (fun i => (t i).val) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hc := dilate (w := w) hs (fun i => (ht i).le) hl
  have hp := ((Collar.subspace Q 1).starProjection.continuous.continuousAt.tendsto.comp hc).norm
  have he : Outer.predict (1/4) w = Collar.project 1 (Outer.predict (1/8) w) := by
    let z := Collar.project 1 (Outer.predict (1/8) w)
    suffices hh : ‖Outer.predict (1/4) w‖^2 ≤ ‖z‖^2 by
      have hi : ⟪Outer.predict (1/4) w,z⟫_ℝ = ‖z‖^2 := by
        have hg : Germ 1 z := Collar.germ _ _
        rw [Outer.inner (Outer.germ hg le_rfl),
          ← Outer.inner (Outer.germ hg (show (1:ℝ)/8 ≤ 1/4 by norm_num)),
          ← Collar.inner hg,real_inner_self_eq_norm_sq]
      have hn : ‖Outer.predict (1/4) w - z‖^2 ≤ 0 := by
        rw [norm_sub_sq_real,hi]
        linarith only [hh]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _))))
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hp.pow 2) ?_
    filter_upwards [hl.eventually_lt_const (show (1:ℝ) < 4/3 by norm_num)] with i hi
    have ha : 3/4 < (t i).val⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (t i).property]
      norm_num
      linarith only [hi]
    have hb := inv_lt_one_of_one_lt₀ (ht i)
    have hu := h ((t i).val⁻¹/4) (by linarith only [ha]) (by linarith only [hb])
    rw [show 4*((t i).val⁻¹/4) = (t i).val⁻¹ by ring] at hu
    exact hu.trans (transfer hs _ hi)
  rw [he]
  exact Collar.germ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Adjacent
end
