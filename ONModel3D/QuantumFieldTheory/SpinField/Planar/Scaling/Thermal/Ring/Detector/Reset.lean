module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Scale

/-! The reset can be tested in a single annulus of fixed positive
physical radii. This annulus depends on the detector geometry, with no
restriction on its aspect ratio from above. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.SourceBounds

open Filter StatisticalMechanics
open Detection.Trim (Support cost)
open Wall (active scale)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
    {d A s : ℝ} {B K R n : ℕ} {r : ℕ → ℕ}

private theorem outside (hR : (B : ℝ) < R * s)
    (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, B * n + 1 ≤ R * r n := by
  have ht : Tendsto (fun n => ((R * r n : ℕ) : ℝ) / n) atTop (𝓝 (R * s)) := by
    simpa only [Nat.cast_mul,mul_div_assoc] using hr.const_mul (R : ℝ)
  filter_upwards [ht.eventually_const_lt hR,eventually_gt_atTop 0] with n hn hn'
  apply Nat.succ_le_of_lt
  exact_mod_cast (lt_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hn

private theorem gap (e : Bool)
    (h : 3 ≤ scale B K e * n / B) {x : Site} (hx : x ∈ active B K n e) :
    x ∉ box (8 * ⌊scale B K e / (32 * B : ℝ) * n⌋₊) := by
  intro hmem
  have hl := (Finset.mem_filter.mp hx).2.1
  have hu := Critical.mem_box_norm.mp hmem
  rw [Nat.cast_mul, Nat.cast_ofNat] at hu
  have he : scale B K e / (32 * B : ℝ) * n = scale B K e * n / B / 32 := by ring
  rw [he] at hu
  linarith only [h,hl,hu,Nat.floor_le (by linarith only [h] :
    0 ≤ scale B K e * n / B / 32)]

theorem reset (h : SourceBounds l N P d A) (hn : Tendsto N l atTop)
    (hB : 8 < B) (hK : 256 ≤ K) (e : Bool) :
    ∃ M > (0 : ℝ), ∀ᶠ i in l, ∃ t L : ℕ, 1 ≤ t ∧ 64*t ≤ L ∧
      active B K (N i) e ⊆ box L \ box (8*t) ∧
      Support (P i) t L ∧ cost (P i) t L ≤ M := by
  let a := scale B K e / (32 * B : ℝ)
  let r := fun n : ℕ => ⌊a * n⌋₊
  have he : 0 < scale B K e := by
    cases e
    · exact Ring.inner_pos hB hK
    · exact zero_lt_one
  have ha : 0 < a := by unfold a; positivity
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨R,hR⟩ := exists_nat_gt (max ((B : ℝ) / a) 64)
  have hlarge : 64 ≤ R := by exact_mod_cast ((le_max_right ..).trans_lt hR).le
  have hout := outside ((div_lt_iff₀ ha).mp ((le_max_left ..).trans_lt hR)) hr
  have hA := h.positive
  refine ⟨A^2 * (R : ℝ)^d,by positivity,?_⟩
  filter_upwards [hn.eventually hout,h.band hn ha hr (by omega : 4 ≤ R),
    ((Detection.scale_large hB hK e).comp hn).eventually (eventually_ge_atTop 3)] with i ho hb hne
  refine ⟨_,_,hb.1.positive,Nat.mul_le_mul_right _ hlarge,?_,hb⟩
  intro x hx
  exact Finset.mem_sdiff.mpr
    ⟨Critical.Cut.box_subset ho (Finset.mem_filter.mp hx).1,gap e hne hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.SourceBounds
