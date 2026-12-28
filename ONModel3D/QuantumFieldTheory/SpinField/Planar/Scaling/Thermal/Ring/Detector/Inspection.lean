module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Scale

/-! Apply the one-radius estimates to every inspection band. The same
cost constant works before fixing the separations of the inspections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.SourceBounds

open Filter
open Wall (scale)
open Detection (rings initial start Prepared)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
    {d A s : ℝ} {B K R G : ℕ}

private theorem rounded (hs : 0 < s) (k : ℕ) :
    Tendsto (fun n : ℕ => (↑⌈s * n + (k : ℝ)⌉₊ : ℝ) / n) atTop (𝓝 s) := by
  have hk : Tendsto (fun n : ℕ => (k : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((tendsto_nat_ceil_mul_div_atTop hs.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).add hk
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [Nat.ceil_add_natCast (by positivity), Nat.cast_add,add_div]
  rfl

theorem ratio (hB : 8 < B) (hK : 256 ≤ K) (e side : Bool) :
    ∃ a > (0 : ℝ), Tendsto (fun n => (initial B K n e side : ℝ) / n) atTop (𝓝 a) := by
  have hs : 0 < scale B K e := by
    cases e
    · exact Ring.inner_pos hB hK
    · exact zero_lt_one
  cases side
  · refine ⟨scale B K e / B, by positivity, ?_⟩
    refine (rounded (s := scale B K e / B) (by positivity) 2).congr fun n => ?_
    simp [initial,start,Detection.left,div_mul_eq_mul_div]
  · refine ⟨2 * scale B K e, by positivity, ?_⟩
    refine (rounded (s := 2 * scale B K e) (by positivity) 0).congr fun n => ?_
    simp [initial,start,mul_assoc]

theorem prepared (h : SourceBounds l N P d A) (hn : Tendsto N l atTop)
    (hB : 8 < B) (hK : 256 ≤ K) (hR : 4 ≤ R) (hG : 1 ≤ G) (e : Bool) :
    ∀ᶠ i in l, Prepared (P i) B K (N i) R G e (A^2) d := by
  unfold Prepared
  refine eventually_all.mpr fun side => ?_
  obtain ⟨s,hs,hr⟩ := ratio hB hK e side
  refine (eventually_all_finite (Set.finite_Iio 24)).mpr fun j _ => ?_
  have hj : Tendsto (fun n => ((rings R G B K n e side).t j : ℝ) / n)
      atTop (𝓝 (↑((G*R)^j) * s)) := by
    change Tendsto (fun n => (↑((G*R)^j * initial B K n e side) : ℝ) / n) _ _
    simpa only [Nat.cast_mul,mul_div_assoc] using hr.const_mul (↑((G*R)^j) : ℝ)
  exact h.band hn (by positivity) hj hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.SourceBounds
