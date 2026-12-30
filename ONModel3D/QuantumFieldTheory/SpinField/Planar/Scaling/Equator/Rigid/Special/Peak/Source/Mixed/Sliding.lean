module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Both horizontal coordinates can be realized on the original
mesh by the physical translation operators. The displacements
are obtained from the grid, with no shift of the terminal plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid)
open Peak.Wall (terminal tendsto_terminal)
open Peak.Wall.Width (Reading)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (plane)
open WallFilter.Shift (Sliding tangent)
open Displacement (step step_other)

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {C : Frame P (u : Filter ℕ)} {j : P.E → H} {M : Translation H}
    {X : ℕ → Observable} {x : H} {v : Point 2} {s : ℝ}

def translateVector (M : Translation H) (v : Point 2) (x : H) :=
  M.op (v 0 • plane Complex.I + v 1 • plane 1) x

private theorem ratio (g : Grid hν u t) {m : ℕ → ℕ} {v : ℝ}
    (hm : Tendsto (fun i => (m i : ℝ) / terminal (t i)) u (𝓝 v)) :
    Tendsto (fun i => (g.a i).val * (m i : ℝ)) u (𝓝 v) := by
  have hr := hm.mul (tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp g.tends))
  rw [mul_one] at hr
  refine hr.congr' ?_
  filter_upwards [(tendsto_terminal.comp g.tends).eventually_gt_atTop 0] with i hi
  rw [g.scale, inv_mul_eq_div]
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hi.ne')

theorem shift_reading (g : Grid hν u t) (hl : Sliding C (terminal ∘ t) j M)
    (hx : ∀ᶠ i in u, IsBoundedObservable (X i)) (hr : Reading C (terminal ∘ t) j X s x)
    (hv₀ : 0 < v 0) (hv₁ : 0 < v 1) (hv₂ : v 2 = 0) :
    ∃ w : ℕ → Site, Tendsto (fun i => Stress.position (g.a i) (w i)) u (𝓝 v) ∧
      (∀ i, w i 2 = 0) ∧
      Reading C (terminal ∘ t) j (fun i => shift (w i) (X i)) s (translateVector M v x) := by
  obtain ⟨m, hm, h₁⟩ := hl.read (by decide : (1 : Fin 3) ≠ 2) hv₁ hx hr
  have hb : ∀ᶠ i in u, IsBoundedObservable (shift (m i • step 1) (X i)) :=
    hx.mono fun i hi => hi.translate (m i • step 1)
  obtain ⟨n, hn, h₀⟩ := hl.read (by decide : (0 : Fin 3) ≠ 2) hv₀ hb h₁
  refine ⟨fun i => n i • step 0 + m i • step 1, ?_, fun i => ?_, ?_⟩
  · refine tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · simpa [Stress.position, step] using ratio g hn
    · simpa [Stress.position, step] using ratio g hm
    · change Tendsto (fun i => Stress.position (g.a i) (n i • step 0 + m i • step 1) 2) u
        (𝓝 (v 2))
      simp [Stress.position, step, hv₂]
  · simp [step]
  · simpa only [shift_shift, translateVector, M.add, mul_apply_eq_comp, tangent,
      Matrix.cons_val_one, Matrix.cons_val_zero] using h₀


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
