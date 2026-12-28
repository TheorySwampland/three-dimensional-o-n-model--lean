module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Transfer

/-!
# A magnetic correction at every fixed mirror ratio

The preliminary fit may use more rows at greater accuracy. The final
fit only uses a fixed number of low-mode basis vectors. Thus both its
degree and coefficient bound are independent of the distance ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

variable {B D : ℝ} {N a : ℕ}

theorem second_difference (ν : ProbabilityMeasure (SpinConfiguration 2)) {P Q : Poly r}
    (hp : second ν P.eval ≤ B) (hq : second ν Q.eval ≤ D) :
    second ν (difference P Q).eval ≤ 2 * B + 2 * D := by
  rw [eval_difference]
  refine (second_chain ν P.continuous (P.continuous.sub Q.continuous)).trans ?_
  rw [sub_sub_cancel]
  exact add_le_add (mul_le_mul_of_nonneg_left hp zero_le_two)
    (mul_le_mul_of_nonneg_left hq zero_le_two)

theorem final_estimate (hν : IsFreeBoundaryState betaChi ν)
    (P Q : Poly r) (i : Fin 3) (hN : 0 < N) (ha : 128*r ≤ a) (hb : a ≤ N*r)
    (he : Shell.mirror ν (Flow.J r i - P.eval) a ≤ 1 / (N:ℝ)^12)
    (hh : (a:ℝ)^12 * Shell.mirror ν (difference P Q).eval a ≤ B * (r:ℝ)^12) :
    (a:ℝ)^12 * Shell.mirror ν (Flow.J r i - Q.eval) a ≤ (1 + B) * (r:ℝ)^12 := by
  rw [eval_difference] at hh
  have hx := mirror_chain hν (.of_continuous (Flow.J_continuous r i))
    (.of_continuous P.continuous) (.of_continuous Q.continuous)
    ((Flow.J_dependsOn r i).mono (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (by omega)))) P.depends Q.depends (by omega : 18*r ≤ a)
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [mul_add, add_mul, one_mul]
  refine add_le_add ?_ hh
  have hle : (a:ℝ) ≤ (N:ℝ) * r := by exact_mod_cast hb
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), mul_comm ((r:ℝ)^12), ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle _

theorem matching (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hp : Prepared ν) : MirrorMatching ν := by
  let : FiniteDimensional ℝ (low K Δ) := Visible.Volume.finite hν hS h ht 24
  obtain ⟨B,hB,hh⟩ := hp
  obtain ⟨d,C,b,hC,hb,hcorr⟩ := correction hν hS h
    (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < B + 1))
  obtain ⟨D,hD,hq⟩ := poly_bound hν d hC
  let E := 2 * B + 2 * D
  refine ⟨d,max C (1 + bound E),hC.trans_le (le_max_left ..),?_⟩
  intro N hN
  have hn : 0 < N := by omega
  obtain ⟨d',C',hC',happrox⟩ := hh (1 / (N:ℝ)^12) (by positivity)
  obtain ⟨ρ₁,hρ₁,h₁⟩ := (inner_model (magnetic_conformal
    (magneticExtension_conformal hν hS h))).square hν hS h d' hC' one_pos
  obtain ⟨ρ₂,hρ₂,h₂⟩ := uniform_decay hν hS h (d'+d)
    (hC'.trans_le (le_max_left C' C)) E hN
  let ρ := min b (min ρ₁ ρ₂)
  have hρ : 0 < ρ := lt_min hb (lt_min hρ₁ hρ₂)
  have ha : ρ ≤ ρ₁ := (min_le_right ..).trans (min_le_left ..)
  have hu : ρ ≤ ρ₂ := (min_le_right ..).trans (min_le_right ..)
  filter_upwards [happrox, hcorr, h₁ ρ hρ ha, h₂ ρ hρ hu, eventually_gt_atTop 0]
    with r hf hc hi hl hr i
  obtain ⟨P,hP,hodd,hp₂,he⟩ := hf i
  have hs : ‖input K Δ z ρ P‖ ≤ Real.sqrt (B + 1) :=
    Real.le_sqrt_of_sq_le ((hi P hP).trans (add_le_add hp₂ le_rfl))
  obtain ⟨Q,hQ,ho,hz⟩ := hc ρ hρ (min_le_left ..) _ hs (input_span hr hρ hodd)
  have hunit := (Report.unit_pos hν hr).le
  refine ⟨Q,hQ.enlarge (le_max_left ..) hunit, ho, ?_⟩
  have hzero : project K Δ (input K Δ z ρ (difference P Q)) = 0 := by
    rw [input, table_difference, map_sub]
    exact sub_eq_zero.mpr hz.symm
  have hd := hl _ (bound_difference hunit hP hQ)
    (second_difference ν (P := P) (Q := Q) hp₂ (hq r hr Q hQ).1) hzero
  intro a ha' hu'
  exact (final_estimate hν P Q i hn ha' hu' (he a ha') (hd a ha' hu')).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
