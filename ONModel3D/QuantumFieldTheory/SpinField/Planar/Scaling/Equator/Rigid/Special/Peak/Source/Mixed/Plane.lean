module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One test vector on a far plane reads the pairing with the
displaced scalar for every clean configuration on the near side.
The far vector is independent of the magnetic marks and positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics
open Thermal.Exclusion.Delete.Exterior (time_order)
open Selection.Threshold (Fiber)
open Insertion (axisSite)

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {s : ℝ} {w : ℕ → Site} {v : Point 2} {q : ℕ → ℕ}

theorem paired_test (ht : Current.BoundedTwist) (hs : 0 < s)
    (hx : PowerPrice u E.N E.X 3) (hX : ∀ᶠ i in u, WallFilter.Scalar (E.X i))
    (hq : Tendsto (fun i => (q i : ℝ) / E.N i) u (𝓝 s))
    (hw : Tendsto (fun i => Stress.position (mesh (E.N i)) (w i)) u (𝓝 v))
    (hw₂ : ∀ᶠ i in u, w i 2 = 0) (hv : ‖v‖ < s / 512) :
    ∃ y : H, Peak.Wall.Width.Reading E.C E.N E.j (fun i => shift (w i) (E.X i)) s y ∧
      ∀ Z, E.ready s Z →
      Tendsto (fun i => Gap.pairing E.ν (E.family Z i) (shift (axisSite (q i) + w i) (E.X i)))
        u (𝓝 (E.test s Z y)) := by
  have hn := E.planes.top
  obtain ⟨D, hD, hp⟩ := shift_price ht hn hx hw hv
  have hr := shift_radius hn (by positivity : 0 < s / 512)
  obtain ⟨y, hy, _⟩ := E.planes.reads (by positivity) hr hD hp (by linarith : 32 * (8 * (s / 512)) ≤ s)
  refine ⟨y, hy, fun Z hZ => ?_⟩
  obtain ⟨x, h⟩ := hZ.reads
  obtain ⟨p, d, M, hd, hp', _, hc, hl⟩ := hZ
  rw [E.test_apply hs h]
  refine (reading_pair h hy hq).congr' ?_
  filter_upwards [hX, hw₂, hp, hc, (time_order hn hr hq (by linarith)).1,
    (time_order hn hp' hq (by linarith)).1] with i hi hw' hy' hx' hr' hp''
  exact (mirror_pair E.free hx'.1 hy'.1 (dependsOn_box_mono hp''.le hx'.2.1)
    (dependsOn_box_mono hr'.le hy'.2.1) hi hw').symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
