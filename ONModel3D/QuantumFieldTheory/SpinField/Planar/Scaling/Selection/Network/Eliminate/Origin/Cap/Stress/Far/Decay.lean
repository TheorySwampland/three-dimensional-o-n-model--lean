module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In two distant boxes the centered spectator gains a power strictly
larger than one. The stress template pays the inverse cube of the distant
radius. Both estimates hold before taking a lattice limit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation Metric
open Planar.Stress (position)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg tendsto_radius_steps)
open Planar.Stress.Fixed.Construction.Mesh.Grid (centered)
open Planar.Stress.Fixed.Gap (pairing)
open Planar.Stress.Fixed.Gap.Infinity (two_box)
open Current.Lattice.Sector.Moment (bounded_centered)
open Mobius Mobius.Table
open Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R H A M r : ℝ} (m : Mesh ν F p Q R)

private theorem radii (hH : 0 < H) {l : ℕ → ℕ}
    (hl : Tendsto (fun k => (m.spacing k).val * (l k : ℝ)) atTop (𝓝 H))
    (hr : 64*H < r) (y : Point 2) (hy : r ≤ ‖y‖) (hp : 0 < r/64) :
    let q := (m.shift y (r/64) hp.le).radius
    ∀ᶠ k in atTop, l k ≤ q k ∧ (l k : ℝ) / q k ≤ 128*H/r ∧
      10*((q k : ℝ) + q k) < ‖cell (m.spacing k) y‖ := by
  intro q
  have hq : Tendsto (fun k => (m.spacing k).val * (q k : ℝ)) atTop (𝓝 (r/64)) :=
    (m.shift y (r/64) hp.le).scale
  have hx : Tendsto (fun k => position (m.spacing k) (cell (m.spacing k) y)) atTop (𝓝 y) :=
    tracks_cell m.vanishing _ _ (Set.mem_univ y)
  have hr₀ : 0 < r := by linarith only [hp]
  have hrat : H/(r/64) < 128*H/r := by
    rw [div_div_eq_mul_div,div_lt_div_iff_of_pos_right hr₀]
    linarith
  filter_upwards [hl.eventually_lt hq (by linarith only [hr]),
    (hl.div hq hp.ne').eventually_le_const hrat,
    ((hq.add hq).const_mul 10).eventually_lt hx.norm (by linarith only [hr₀,hy])] with k hk hu hd
  have ha := (m.spacing k).property
  rw [show ‖position (m.spacing k) (cell (m.spacing k) y)‖ =
    (m.spacing k).val * ‖cell (m.spacing k) y‖ from norm_sample_site _ _] at hd
  refine ⟨Nat.cast_le.mp ((mul_lt_mul_iff_right₀ ha).mp hk).le,?_,?_⟩
  · simpa only [Pi.div_apply,mul_div_mul_left _ _ ha.ne'] using hu
  · rw [← mul_add,mul_left_comm] at hd
    exact (mul_lt_mul_iff_right₀ ha).mp hd

theorem decay (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hA : 0 ≤ A) (hM : 0 < M) :
    ∃ D g : ℝ, 0 ≤ D ∧ 1 < g ∧ ∀ᶠ r : ℝ in atTop, ∀ y : Point 2, r ≤ ‖y‖ →
      ∀ {Y : ℕ → Observable} {Z : Table}, Input (m.shift 0 H hH.le) Y A →
      Z ∈ Clean (ball 0 (r/64)) → Priced hν F p Q Z (r/64) (M/(r/64)^(3:ℝ)) →
      ∀ᶠ k in atTop, |pairing ν (centered ν (project (Y k))) (m.read hν (place y Z) k)| ≤
        D * r^(-g) * r^(-(3:ℝ)) := by
  obtain ⟨g,C,hg,hC,hgain⟩ := gain hν Current.bounded_twist
  obtain ⟨B,hB,hcontrol⟩ := Planar.Stress.Fixed.Gap.Compact.productControl hν Current.bounded_twist
  let D := B^2 * (C * (128*H)^g * A * (2*M*64^(3:ℝ)))
  let L := m.shift 0 H hH.le
  have hl := tendsto_radius_steps m.vanishing hH (p := L.radius) L.scale
  refine ⟨D,g,by unfold D; positivity,hg,?_⟩
  filter_upwards [eventually_gt_atTop (64*H)] with r hr
  intro y hy Y Z hY hZ hprice
  have hr₀ : 0 < r := (mul_pos (by norm_num) hH).trans hr
  have hp : 0 < r/64 := by positivity
  let N := m.shift y (r/64) hp.le
  let V := M/(r/64)^(3:ℝ)
  have hV : 0 < V := by unfold V; positivity
  have hq := tendsto_radius_steps m.vanishing hp (p := N.radius) N.scale
  filter_upwards [hl.eventually hgain,hY.finite,hY.inside,hY.price,
    radii m hH (l := L.radius) L.scale hr y hy hp,hq.eventually_ge_atTop 2,
    N.inside (hν := hν) hZ,hprice N V hV] with k hk hb hs ht hrad hn hz hpr
  let X := centered ν (project (Y k))
  have hX : IsBoundedObservable X := bounded_centered (project_bounded hb)
  have hs' : DependsOn X (box (N.radius k) : Set Site) :=
    Planar.Stress.Fixed.dependsOn_box_mono hrad.1
      (fun _ _ h => congrArg (· - _) (project_support hs h))
  have hg' : 0 ≤ g := zero_le_one.trans hg.le
  have hc : prediction X (N.radius k) ≤ C * (128*H/r)^g * A := by
    refine (hk _ hb hs _ hrad.1).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad.2.1 hg') hC.le)
      ht (prediction_nonneg _ _) (by positivity)
  have hread : IsBoundedObservable (N.read hν Z k) := sample_bounded _ _ _
  rw [read_shift hν m y hp.le Z k]
  refine (two_box hcontrol hn hrad.2.2 hX hread hs' hz hc hpr).trans_eq ?_
  change B^2 * (C * (128*H/r)^g * A * (V+V)) = _
  unfold D V
  rw [Real.div_rpow (by positivity) hr₀.le,Real.div_rpow hr₀.le (by norm_num),
    Real.rpow_neg hr₀.le,Real.rpow_neg hr₀.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far
end
