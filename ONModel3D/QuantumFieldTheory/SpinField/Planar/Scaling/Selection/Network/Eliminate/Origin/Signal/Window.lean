module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Average
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed physical windows for the magnetic report. The unit
lattice cell integral is exactly the physical cell average. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Window

open Critical Filter MeasureTheory QFTInfra.Foundation Stress
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Response
open scoped Topology ContDiff

variable {m : ℕ} (d : Match.Design m) {c : ℝ}

private def value (c : ℝ) (j : Fin m) (y : Point 2) : ℝ :=
  d.W.value (((d.k : ℝ) / c) • y - Grid.embed (d.z j))

private theorem value_smooth (c : ℝ) (j : Fin m) :
    ContDiff ℝ ∞ (value d c j) :=
  d.W.smooth.comp (by fun_prop)

private theorem support_profile (c : ℝ) (j : Fin m) {y : Point 2}
    (hy : y ∈ tsupport (value d c j)) :
    ‖((d.k : ℝ) / c) • y - Grid.embed (d.z j)‖ ≤ 1 / 2 := by
  let F (y : Point 2) := ((d.k : ℝ) / c) • y - Grid.embed (d.z j)
  have hc : Continuous F := by fun_prop
  have hs : Function.support (value d c j) ⊆ F ⁻¹' Metric.closedBall 0 (1 / 2) :=
    fun _ hx => d.W.support (subset_tsupport _ hx)
  have h := closure_minimal hs (Metric.isClosed_closedBall.preimage hc) hy
  simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, F] using h

private theorem value_compact (c : ℝ) (j : Fin m) : HasCompactSupport (value d c j) := by
  let K := ‖Grid.embed (d.z j)‖ + (1 / 2)
  let scale := (d.k : ℝ) / c
  apply (isCompact_closedBall (0 : Point 2) (K / ‖scale‖)).of_isClosed_subset (isClosed_tsupport _)
  intro y hy
  have hp := support_profile d c j hy
  change ‖scale • y - Grid.embed (d.z j)‖ ≤ 1 / 2 at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hs : scale = 0
  · rw [hs, zero_smul, zero_sub, norm_neg, Grid.norm_embed] at hp
    have hprod : 1 * (4 : ℝ) ≤ d.M * (d.k : ℝ) :=
      mul_le_mul d.hM d.hk (by norm_num) (zero_le_one.trans d.hM)
    exact False.elim (by linarith only [hp, (d.center j).1, hprod])
  · apply (le_div_iff₀ (norm_pos_iff.mpr hs)).mpr
    rw [mul_comm, ← norm_smul]
    exact (norm_le_norm_sub_add (scale • y) (Grid.embed (d.z j))).trans
      (by dsimp [K]; linarith only [hp])

/-- The report window at fixed physical scale. -/
def test (c : ℝ) (j : Fin m) : RealTest :=
  (value_compact d c j).toSchwartzMap (value_smooth d c j)

@[simp] theorem test_apply (c : ℝ) (j : Fin m) (y : Point 2) :
    test d c j y = d.W.value (((d.k : ℝ) / c) • y - Grid.embed (d.z j)) := by rfl

theorem test_compact (c : ℝ) (j : Fin m) : HasCompactSupport ⇑(test d c j) :=
  value_compact d c j

theorem test_support (hc : 0 < c) (j : Fin m) {y : Point 2}
    (hy : y ∈ tsupport ⇑(test d c j)) :
    4 * c * d.M ≤ ‖y‖ ∧ ‖y‖ ≤ 60 * c * d.M := by
  have hk : 0 < (d.k : ℝ) := by linarith only [d.hk]
  have hscale : 0 < (d.k : ℝ) / c := div_pos hk hc
  have hp := support_profile d c j hy
  let p := (((d.k : ℝ) / c) • y)
  let q := Grid.embed (d.z j)
  have hu := norm_le_norm_sub_add p q
  have hv := norm_le_norm_sub_add q p
  rw [norm_sub_rev q p] at hv
  have hl : 5 * (d.M * (d.k : ℝ)) ≤ ‖q‖ := (Grid.norm_embed _).symm ▸ (d.center j).1
  have hh : ‖q‖ ≤ 50 * (d.M * (d.k : ℝ)) := (Grid.norm_embed _).symm ▸ (d.center j).2
  have hprod : (1 : ℝ) * 4 ≤ d.M * (d.k : ℝ) :=
    mul_le_mul d.hM d.hk (by norm_num) (zero_le_one.trans d.hM)
  have eq : ‖p‖ = ((d.k : ℝ) / c) * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hscale.le]
  have elo : ((d.k : ℝ) / c) * (4 * c * d.M) = 4 * (d.M * (d.k : ℝ)) := by field_simp
  have ehi : ((d.k : ℝ) / c) * (60 * c * d.M) = 60 * (d.M * (d.k : ℝ)) := by field_simp
  change ‖p - q‖ ≤ 1 / 2 at hp
  constructor <;> apply le_of_mul_le_mul_left _ hscale
  · rw [elo, ← eq]
    linarith only [hp, hv, hl, hprod]
  · rw [ehi, ← eq]
    linarith only [hp, hu, hh, hprod]

/-- The dimensionless profile on a lattice cell equals the fixed test
averaged over its corresponding physical cell. -/
theorem cell_eq (hc : 0 < c) {a : Spacing} {s : ℕ} (hscale : a.val * ((s : ℝ) / d.M) = c)
    (j : Fin m) (x : Site) :
    (∫ t in Cell.cube, d.W.profile d.k none 1
      (((d.k : ℝ) / ((s : ℝ) / d.M)) •
        (Grid.embed x + t - (((s : ℝ) / d.M) / (d.k : ℝ)) • Grid.embed (d.z j)))) =
    Cell.average (test d c j) a.val (position a x) := by
  let ℓ := (s : ℝ) / d.M
  have hs : ℓ ≠ 0 := by
    intro h
    rw [show (s : ℝ) / d.M = 0 from h, mul_zero] at hscale
    exact hc.ne' hscale.symm
  have hk : (d.k : ℝ) ≠ 0 := by linarith only [d.hk]
  have hmul : ((d.k : ℝ) / c) * a.val = (d.k : ℝ) / ℓ := by
    rw [← hscale]
    change (d.k : ℝ) / (a.val * ℓ) * a.val = (d.k : ℝ) / ℓ
    field_simp [a.property.ne', hs]
  have hunit : ((d.k : ℝ) / ℓ) * (ℓ / (d.k : ℝ)) = 1 := by field_simp
  rw [Cell.average]
  apply integral_congr_ae
  exact .of_forall fun t => by
    have hturn (y : Point 2) : Grid.turn (1⁻¹) y = y := by
      simp [Grid.turn]
      exact WithLp.ofLp_toLp 2 y
    change d.W.profile d.k none 1
      (((d.k : ℝ) / ℓ) • (Grid.embed x + t - (ℓ / (d.k : ℝ)) • Grid.embed (d.z j))) =
        test d c j (position a x + a.val • t)
    rw [Grid.Window.profile, hturn, test_apply]
    congr 1
    change _ = ((d.k : ℝ) / c) • (a.val • Grid.embed x + a.val • t) - Grid.embed (d.z j)
    simp only [smul_sub, smul_add, smul_smul, hmul, hunit, one_smul]

private theorem average_uniform (c : ℝ) {a : ℕ → Spacing} (ha : Vanishing a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (j : Fin m) (y : Point 2),
      |Cell.average (test d c j) (a i).val y - test d c j y| ≤ ε := by
  refine eventually_all.mpr fun j => ?_
  let f := test d c j
  have hf : UniformContinuous f :=
    (test_compact d c j).uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  filter_upwards [ha.eventually_lt_const hδ] with i hi y
  let H (t : Point 2) := f (y + (a i).val • t)
  have hcont : Continuous H := f.continuous.comp (by fun_prop)
  have hH : IntegrableOn H Cell.cube := hcont.continuousOn.integrableOn_compact Cell.compact_cube
  have hfconst : IntegrableOn (fun _ : Point 2 => f y) Cell.cube :=
    integrableOn_const (Cell.compact_cube.measure_lt_top.ne)
  have hconst : (∫ _ in Cell.cube, f y) = f y := by
    rw [setIntegral_const, Cell.cube_mass, one_smul]
  have heq : (∫ t in Cell.cube, H t - f y) = Cell.average f (a i).val y - f y :=
    (integral_sub hH hfconst).trans (by rw [hconst]; rfl)
  change |Cell.average f (a i).val y - f y| ≤ ε
  rw [← heq, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (f := fun t => H t - f y)
    Cell.compact_cube.measure_lt_top ?_).trans_eq (by rw [Cell.cube_mass, mul_one])
  intro t ht
  have hd : dist (y + (a i).val • t) y < δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact ((Cell.displacement ht (a i).val).trans_eq (abs_of_pos (a i).property)).trans_lt hi
  exact (by simpa only [dist_eq_norm, H] using hmod hd : ‖H t - f y‖ < ε).le

theorem approximation (hc : 0 < c) {a : ℕ → Spacing} {s : ℕ → ℕ} (ha : Vanishing a)
    (hscale : ∀ᶠ i in atTop, (a i).val * ((s i : ℝ) / d.M) = c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (j : Fin m) (x : Site),
      |(∫ t in Cell.cube, d.W.profile d.k none 1
        (((d.k : ℝ) / ((s i : ℝ) / d.M)) •
          (Grid.embed x + t - (((s i : ℝ) / d.M) / (d.k : ℝ)) • Grid.embed (d.z j)))) -
        test d c j (position (a i) x)| ≤ ε := by
  filter_upwards [hscale, average_uniform d c ha ε hε] with i hi hv j x
  rw [cell_eq d hc hi]
  exact hv j _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Window
end
