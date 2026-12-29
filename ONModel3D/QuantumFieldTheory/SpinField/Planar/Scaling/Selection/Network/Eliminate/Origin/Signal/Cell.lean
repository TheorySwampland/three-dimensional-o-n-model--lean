module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sampled physical test has the same magnetic scale as the
original cell-averaged report, with a coefficient error tending to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Cell

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation Stress Stress.Fixed
open Stress.Fixed.Construction.Mesh
open Equator.Rigid (axialUnit)
open Recovery.Strong.Mesh (field)
open scoped Topology InnerProductSpace

variable {m : ℕ} {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν) (d : Match.Design m)
    {c : ℝ}

/-- The coefficient sampled at the actual lattice site in the axial unit. -/
def coeff (c : ℝ) (a : Spacing) (s : ℕ) (u : Fin m → ℝ) (j : Fin m) (x : Site) : SpinSpace 2 :=
  ((a.val ^ 3 * (axialUnit hν a).val) *
    (Scale.factor hν d a s u j * Window.test d c j (position a x))) •
      EuclideanSpace.single (d.color j) 1

private theorem unit_pos (a : Spacing) : 0 < a.val ^ 3 * (axialUnit hν a).val :=
  mul_pos (pow_pos a.property _) (axialUnit hν a).property

private theorem scaled_factor (a : Spacing) (s : ℕ) (u : Fin m → ℝ) (j : Fin m) :
    (a.val ^ 3 * (axialUnit hν a).val) * Scale.factor hν d a s u j =
      Real.sqrt (u j) * Real.sqrt ((d.k : ℝ)^3) * Grid.normalization ν ((s : ℝ) / d.M) := by
  rw [Scale.factor, ← mul_div_assoc, mul_comm (a.val ^ 3 * (axialUnit hν a).val),
    mul_div_cancel_right₀ _ (unit_pos hν a).ne']

private theorem axis_sub (j : Fin 2) (a b : ℝ) :
    (a • EuclideanSpace.single j 1 : SpinSpace 2) - b • EuclideanSpace.single j 1 =
      (a - b) • EuclideanSpace.single j 1 := by
  exact (sub_smul a b (EuclideanSpace.single j (1 : ℝ))).symm

private theorem axis_norm (j : Fin 2) (a : ℝ) :
    ‖(a • EuclideanSpace.single j 1 : SpinSpace 2)‖ = |a| := by
  change ‖(a • EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))‖ = _
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

private theorem difference (c : ℝ) (a : Spacing) (s : ℕ) (u : Fin m → ℝ)
    (j : Fin m) (x : Site) :
    d.coeff ν s u j x - coeff hν d c a s u j x =
      ((a.val ^ 3 * (axialUnit hν a).val) * (Scale.factor hν d a s u j *
        ((∫ t in Construction.Response.Cell.cube, d.W.profile d.k none 1
          (((d.k : ℝ) / ((s : ℝ) / d.M)) •
            (Grid.embed x + t - (((s : ℝ) / d.M) / (d.k : ℝ)) • Grid.embed (d.z j)))) -
            Window.test d c j (position a x)))) • EuclideanSpace.single (d.color j) 1 := by
  rw [Match.Design.coeff, Grid.Window.weight, coeff, axis_sub]
  congr 1
  rw [← scaled_factor hν d a s u j]
  ring

variable {a : ℕ → Spacing} {s : ℕ → ℕ} {u : ℕ → Fin m → ℝ}
    (ha : Vanishing a) (hc : 0 < c)
    (he : ∀ᶠ i in atTop, (a i).val * ((s i : ℝ) / d.M) = c)
    (hu : ∀ i j, u i j ∈ Set.Icc (1 : ℝ) 2)

include ha hc he hu in
theorem close (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (j : Fin m) (x : Site),
      ‖d.coeff ν (s i) (u i) j x - coeff hν d c (a i) (s i) (u i) j x‖ ≤
        ε * ((a i).val ^ 3 * (axialUnit hν (a i)).val) := by
  obtain ⟨B, hB, hbound⟩ := Scale.bound hν d ha hc he hu
  filter_upwards [hbound, Window.approximation d hc ha he (ε / B) (div_pos hε hB)]
    with i hi hk j x
  rw [difference, axis_norm, abs_mul, abs_of_pos (unit_pos hν (a i)),
    abs_mul, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (unit_pos hν (a i)).le
  exact (mul_le_mul (hi j) (hk j x) (abs_nonneg _) hB.le).trans_eq
    (by rw [mul_comm, div_mul_cancel₀ _ hB.ne'])

private theorem test_bound :
    ∃ C > (0 : ℝ), ∀ (j : Fin m) (y : Point 2), |Window.test d c j y| ≤ C := by
  obtain ⟨C, hC, h⟩ := d.W.exists_bound
  refine ⟨C, hC, fun j y => ?_⟩
  rw [Window.test_apply]
  let t := (((d.k : ℝ) / c) • y - Grid.embed (d.z j))
  by_cases ht : d.W.value t = 0
  · change |d.W.value t| ≤ C
    rw [ht, abs_zero]
    exact hC.le
  · have hh := d.W.support (subset_tsupport _ ht)
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact (h t hh).1

include ha hc he hu in
theorem bound :
    ∃ K > (0 : ℝ), ∀ᶠ i in atTop, ∀ (j : Fin m) (x : Site),
      ‖coeff hν d c (a i) (s i) (u i) j x‖ ≤
        K * ((a i).val ^ 3 * (axialUnit hν (a i)).val) := by
  obtain ⟨B, hB, hbound⟩ := Scale.bound hν d ha hc he hu
  obtain ⟨C, hC, htest⟩ := test_bound d (c := c)
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  filter_upwards [hbound] with i hi j x
  rw [coeff, axis_norm, abs_mul, abs_of_pos (unit_pos hν (a i)),
    abs_mul, mul_comm (B * C)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hi j) (htest j _) (abs_nonneg _) hB.le) (unit_pos hν (a i)).le

private theorem outside_zero (hc : 0 < c) {b : Spacing} {t : ℕ}
    (ht : b.val * ((t : ℝ) / d.M) = c) (j : Fin m) {x : Site}
    (hx : x ∉ Gap.Report.window 256 t) :
    Window.test d c j (position b x) = 0 := by
  by_contra hn
  obtain ⟨hl, hh⟩ := Window.test_support d hc j (subset_tsupport _ hn)
  have hm : 0 < d.M := zero_lt_one.trans_le d.hM
  have hscale : c * d.M = b.val * (t : ℝ) := by
    rw [← ht, mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hs : 0 < b.val * (t : ℝ) := hscale ▸ mul_pos hc hm
  have hnorm : ‖position b x‖ = b.val * ‖x‖ := norm_sample_site _ _
  rw [hnorm, mul_assoc, hscale] at hl hh
  apply hx
  rw [Gap.Report.window, Finset.mem_sdiff, mem_box_norm, mem_box_norm, not_le]
  push_cast
  constructor
  · apply le_of_mul_le_mul_left _ b.property
    nlinarith only [hh, hs]
  · apply lt_of_mul_lt_mul_left _ b.property.le
    linarith only [hl, hs]

variable {S : LatticeFamily}

theorem signal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (d : Match.Design m)
    (hc : 0 < c) (he : ∀ᶠ i in atTop, (a i).val * ((s i : ℝ) / d.M) = c) :
    ∀ᶠ i in atTop, ∀ (σ : SpinConfiguration 2) (j : Fin m),
      Gap.Report.signal 256 (s i) (coeff hν d c (a i) (s i) (u i)) σ j =
        Scale.factor hν d (a i) (s i) (u i) j *
          field S (axialUnit hν) (a i) σ (componentTest (d.color j) (Window.test d c j)) := by
  filter_upwards [he] with i hi σ j
  let V := Gap.Report.window 256 (s i)
  let g : SpinTest 2 := componentTest (d.color j) (Window.test d c j)
  let f (x : Site) : ℝ := (a i).val^3 * ⟪g (position (a i) x), (σ x).val⟫_ℝ
  have hf : HasSum f (S (a i) σ g) := by
    unfold f position
    simpa only [mul_one] using (hS (a i)).2 σ g
  have hz (x : Site) (hx : x ∉ V) : f x = 0 := by
    have hg : g (position (a i) x) = 0 := by
      change (Window.test d c j (position (a i) x)) •
        (EuclideanSpace.single (d.color j) 1 : SpinSpace 2) = 0
      rw [outside_zero d hc hi j hx, zero_smul]
    change (a i).val^3 * ⟪g (position (a i) x), (σ x).val⟫_ℝ = 0
    rw [hg, inner_zero_left, mul_zero]
  have hraw := hf.unique (hasSum_sum_of_ne_finset_zero (s := V) hz)
  change (∑ x ∈ V, ⟪coeff hν d c (a i) (s i) (u i) j x, (σ x).val⟫_ℝ) =
    Scale.factor hν d (a i) (s i) (u i) j * ((axialUnit hν (a i)).val * S (a i) σ g)
  rw [hraw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (d.color j) 1
  let v : EuclideanSpace ℝ (Fin 2) := (σ x).val
  let t : ℝ := Window.test d c j (position (a i) x)
  let A : ℝ := Scale.factor hν d (a i) (s i) (u i) j
  let z : ℝ := (axialUnit hν (a i)).val
  change ⟪((a i).val^3 * z * (A * t)) • e, v⟫_ℝ =
    A * (z * ((a i).val^3 * ⟪t • e, v⟫_ℝ))
  rw [real_inner_smul_left, real_inner_smul_left]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Cell
end
