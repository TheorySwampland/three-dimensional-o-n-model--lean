module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Conserve
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common surrounding wall works for nearby separate configurations
at every sufficiently small choice of the mark widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

open Planar.Stress.Fixed.Construction.WallGate (cost_inner)

def Clear (t : ℝ) (z : Config 2 n) : Prop :=
  256*E.b < t ∧ Free₀ (2*E.b) z ∧ ∀ i, 64*‖z i‖ < t

variable {E} in
theorem Clear.pos (h : E.Clear t z) : 0 < t := by linarith only [E.positive,h.1]

theorem clear_open (t : ℝ) (n : ℕ) : IsOpen {z : Config 2 n | E.Clear t z} := by
  have h : IsOpen {z : Config 2 n | ∀ i, 64*‖z i‖ < t} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (continuous_const.mul (continuous_apply i).norm) continuous_const
  exact isOpen_const.inter ((free_open _ _).inter h)

theorem nearby (hz : E.Clear t z) :
    ∃ R > (0:ℝ), ∀ᶠ y in 𝓝 z,
      (∀ i j, i ≠ j → 10*(R+R) < dist (y i) (y j)) ∧
      (∀ i, 10*(2*E.b+R) < ‖y i‖) ∧ (∀ i, ‖y i‖ + 4*R < t/32) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((E.clear_open t n).mem_nhds hz)
  obtain ⟨R,hR,h⟩ := apart_compact (isCompact_closedBall z r) fun y hy => (hs hy).2.1
  have ht := hz.pos
  let d := min R (t/256)
  have hr₁ : d ≤ R := min_le_left _ _
  have hr₂ : d ≤ t/256 := min_le_right _ _
  refine ⟨d,lt_min hR (by positivity),?_⟩
  filter_upwards [Metric.closedBall_mem_nhds z hr] with y hy
  obtain ⟨h₁,h₂⟩ := h y hy
  exact ⟨fun i j hij => by linarith only [hr₁,h₁ i j hij],
    fun i => by linarith only [hr₁,h₂ i],
    fun i => by linarith only [hr₂,(hs hy).2.2 i]⟩

def boxRadius (E : Experiment u P H) (t : ℝ) (ht : 0 < t) : ℕ → ℕ :=
  (E.mesh.shift 0 (t/32) (by positivity)).radius

theorem box_scale (ht : 0 < t) :
    Tendsto (fun i => (E.mesh.spacing i).val * E.boxRadius t ht i) atTop (𝓝 (t/32)) :=
  (E.mesh.shift 0 (t/32) (by positivity)).scale

theorem box_ratio (ht : 0 < t) :
    Tendsto (fun i => (E.boxRadius t ht i:ℝ)/E.N i) u (𝓝 (t/32)) :=
  E.setup.ratio (E.box_scale ht)

theorem priced_array (hz : E.Clear t z) :
    ∃ B > (0:ℝ), ∀ᶠ q in 𝓝 z ×ˢ fine n, ∀ μ,
      Thermal.Exclusion.Detection.Mixing.Priced ↑u (E.boxRadius t hz.pos)
        (E.family (array E.Δ E.W q.2 μ q.1)) B := by
  obtain ⟨R,hR,h⟩ := E.nearby hz
  obtain ⟨A,hA,hseed⟩ := seed_price E.raw E.probe E.cluster E.templates hR
  have he : ∀ᶠ e in fine n, ∀ i, 0 < e i ∧ 2*e i < R := by
    refine fine_eventually (P := fun r => 0 < r ∧ 2*r < R) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr using ⟨hr.1,by linarith only [hr.2]⟩
  obtain ⟨c,hc,hcost⟩ := cost_inner Current.bounded_twist
  have hs := E.setup.positive
  let q := E.boxRadius t hz.pos
  have h₀ : ∀ᶠ i in u, 0 < q i := by
    have ht := hz.pos
    exact ((E.mesh.shift 0 (t/32) (by positivity)).positive (by positivity)).filter_mono E.setup.large
  have hp : 0 < ∏ _i : Fin n, (A+1) := Finset.prod_pos fun _ _ => by positivity
  refine ⟨c^(n+1)*(E.A * ∏ _i : Fin n, (A+1)),by positivity,?_⟩
  filter_upwards [h.prod_mk he] with y hy μ
  let Z (i : Fin n) := seed E.Δ E.W (y.2 i) (μ i)
  have ha : Apart (2*E.b) y.1 (fun _ => R) Z :=
    ⟨fun _ => hR,fun i => (hseed _ (hy.2 i).1 (hy.2 i).2 _).1,hy.1.1,hy.1.2.1⟩
  exact group_price hc hcost h₀ hs.le E.setup.priced
    (load E.free E.setup.large E.setup.size E.setup.radius E.setup.priced q (E.box_scale hz.pos)
      (by linarith only [hz.1]) ha hy.1.2.2
      (fun i => (hseed _ (hy.2 i).1 (hy.2 i).2 _).2) (fun _ => lt_add_one A))

theorem test_array (hz : E.Clear t z) :
    ∃ B ≥ (0:ℝ), ∀ᶠ q in 𝓝 z ×ˢ fine n, ∀ μ,
      E.ready t (array E.Δ E.W q.2 μ q.1) ∧ ‖E.test t (array E.Δ E.W q.2 μ q.1)‖ ≤ B := by
  obtain ⟨M,hM,h⟩ := E.priced_array hz
  obtain ⟨c,hc,hcost⟩ := cost_inner Current.bounded_twist
  have ht := hz.pos
  have h₀ : 0 < t/32 := by positivity
  refine ⟨c*M,by positivity,?_⟩
  filter_upwards [h] with y hy μ
  have h₁ := E.box_ratio hz.pos
  have hr : E.ready t (array E.Δ E.W y.2 μ y.1) :=
    ⟨_,_,_,h₀,h₁,hM,hy μ,by linarith⟩
  obtain ⟨x,hx⟩ := hr.reads
  exact ⟨hr,(atPlane_norm E.planes.top ht hx).trans
    (read_bound hc hcost E.planes.top h₀ h₁ (hy μ) (by linarith) hx)⟩

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
