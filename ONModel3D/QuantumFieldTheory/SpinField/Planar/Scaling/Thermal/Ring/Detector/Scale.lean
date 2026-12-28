module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Crossing

/-! One-radius estimates for positive sources at arbitrary fixed
physical scales. The lattice radii are allowed to move by lower order
amounts. Only finitely many of these tests are used at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Critical Filter MeasureTheory StatisticalMechanics
open Delete.Source (free density far)
open Delete.Single (depth)
open Wall (nearScale farScale vacuum)
open Detection (rings initial start)
open Thermal.Ring (inner)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
    {d A s : ℝ} {B K R G : ℕ} {r : ℕ → ℕ}

/-- Upper bounds on the two scalar cut expectations. The constants
are common to all fixed physical radii. The starting lattice index
can depend on the radius and on the rounding convention. -/
structure SourceBounds (l : Filter ι) (N : ι → ℕ) (P : ι → Wall.Pair) (d A : ℝ) : Prop where
  positive : 0 < A
  test : ∀ (r : ℕ → ℕ) (s : ℝ), 0 < s →
    Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s) →
    ∀ᶠ i in l,
      DependsOn (P i).X (box (r (N i) / 2) : Set Site) ∧
      DependsOn (P i).Y (far (r (N i))) ∧
      (∫ σ, (P i).X σ ∂free (r (N i))) ≤ A / s^d ∧
      (∫ σ, density (r (N i)) σ * (P i).Y σ ∂vacuum) ≤ A * s^d

namespace SourceBounds

private theorem physical_mul (k : ℕ)
    (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s)) :
    Tendsto (fun n => (↑(k * r n) : ℝ) / n) atTop (𝓝 (k * s)) := by
  simpa only [Nat.cast_mul, mul_div_assoc] using hr.const_mul (k : ℝ)

private theorem linear (k : ℕ) :
    Tendsto (fun n : ℕ => (↑(k*n) : ℝ) / n) atTop (𝓝 (k : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

theorem bound (h : SourceBounds l N P d A) (hB : 8 < B) (hK : 256 ≤ K) :
    ∃ M, ∀ᶠ i in l, Delete.Source.Bound (P i) B K (N i) d M := by
  let a := inner B K / (8 * B : ℝ)
  let c : ℝ := ↑(16 * B)
  have hi := Ring.inner_pos hB hK
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hm := h.test (fun n => depth B K n true) a ha
    ((tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop)
  have ho := h.test (fun n => depth B K n false) c hc (linear (16*B))
  refine ⟨max (nearScale B K d * (A / a^d)) (farScale B d * (A * c^d)), ?_⟩
  filter_upwards [hm,ho] with i hx hy
  refine ⟨hx.1,hy.2.1,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hx.2.2.1
      (by unfold nearScale Ring.inner; positivity)).trans (le_max_left ..)
  · rw [← Delete.Source.second B K]
    exact (mul_le_mul_of_nonneg_left hy.2.2.2
      (by unfold farScale; positivity)).trans (le_max_right ..)

/-- Estimate the cost on a band before inserting any colour events.
The common physical radius cancels, including both lattice roundings. -/
theorem band (h : SourceBounds l N P d A) (hn : Tendsto N l atTop)
    (hs : 0 < s) (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s))
    (hR : 4 ≤ R) :
    ∀ᶠ i in l, Detection.Trim.Support (P i) (r (N i)) (R * r (N i)) ∧
      Detection.Trim.cost (P i) (r (N i)) (R * r (N i)) ≤ A^2 * (R : ℝ)^d := by
  have hu : Tendsto r atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hr.pos_mul_atTop hs tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h'
    exact div_mul_cancel₀ _ (by positivity)
  have hx := h.test (fun n => 4 * r n) _ (by positivity : 0 < (↑(4 : ℕ) : ℝ) * s)
    (physical_mul 4 hr)
  have hy := h.test (fun n => 4 * (R * r n)) _
    (by positivity : 0 < (↑(4 : ℕ) : ℝ) * (R * s)) (physical_mul 4 (physical_mul R hr))
  filter_upwards [hx,hy,(hu.comp hn).eventually (eventually_ge_atTop 1)] with i hi hj hu'
  refine ⟨⟨hu',Nat.mul_le_mul_right _ hR,hi.1,hj.2.1⟩,?_⟩
  have ha := h.positive
  refine le_trans (mul_le_mul hi.2.2.1 hj.2.2.2
    (integral_nonneg fun σ => mul_nonneg (Delete.Source.density_nonneg _ σ)
      ((P i).far_nonneg σ)) (by positivity)) (le_of_eq ?_)
  rw [mul_left_comm (↑(4 : ℕ) : ℝ) (R : ℝ) s,Real.mul_rpow (Nat.cast_nonneg R) (by positivity)]
  field_simp

end SourceBounds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
