module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Drive.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All the logarithmic lengths and probe directions have
common local moduli under motion in the physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter MeasureTheory Real Set Motion
open QFTInfra.Foundation (Point radius)
open Source.Lattice (coordinate_limit curvature_limit Units)
open Critical
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {τ σ r : ℕ → ℝ} {v : ℕ → Point 2}
    {t s w h : ℝ} {x : Point 2}

def length (a : ℝ × ℝ × ℝ × Point 2) (z : Point 2) :=
  a.1 + log (D a.2.1 (a.2.2.1 • z + a.2.2.2))

theorem length_smooth {a : ℝ × ℝ × ℝ × Point 2} (ha : 0 < a.2.1) (z : Point 2) :
    ContDiffAt ℝ 1 (Function.uncurry length) (a,z) := by
  have he : ContDiff ℝ 1 (fun b : (ℝ × ℝ × ℝ × Point 2) × Point 2 =>
      D b.1.2.1 (b.1.2.2.1 • b.2 + b.1.2.2.2)) := by
    simp only [D,Q,quadratic_dot,dotProduct]
    fun_prop
  exact (contDiffAt_fst.comp _ contDiffAt_fst).add
    (he.contDiffAt.log (D_pos ha.le _).ne')

variable (ht : Tendsto τ u (𝓝 t)) (hs : Tendsto σ u (𝓝 s))
    (hx : Tendsto v u (𝓝 x)) (hr : Tendsto r u (𝓝 w)) (hp : 0 < s)

include ht hs hx hr hp

omit ht in
theorem stretch :
    Tendsto (fun i => U (σ i) (v i) (r i)) u (𝓝 (U s x w)) := by
  have hq := curvature_limit hs hx
  have ha := Q_nonneg hp.le x
  exact (hq.const_add 1).div (((hr.pow 2).mul hq).const_add 1) (by positivity)

theorem logarithm :
    Germ u (fun i => lengthLog (τ i) (σ i) (v i) (r i)) (lengthLog t s x w) := by
  have hh := stretch hs hx hr hp
  have hu := U_pos hp.le x w
  have ht' := (ht.add (hh.log hu.ne')).prodMk_nhds (hs.prodMk_nhds
    (((ht.rexp.mul hh).inv₀ (by positivity)).prodMk_nhds (hr.smul hx)))
  exact differentiable (g := length) ht' (length_smooth hp)

omit hr in
theorem scale :
    Tendsto (fun i => chartScale (τ i) (σ i) (v i)) u (𝓝 (chartScale t s x)) :=
  (ht.add (((curvature_limit hs hx).const_add 1).log (D_pos hp.le x).ne')).rexp.div
    hs.sqrt (Real.sqrt_pos.mpr hp).ne'

omit ht hs hx hr hp in
theorem probe_eq (t s h : ℝ) (x : Point 2) (w : ℝ) :
    Lattice.direction t s h x w = sensor h (atPoint s x,(chartScale t s x)⁻¹,-w) := rfl

theorem probe (hh : 0 < h) (hy : h < ‖atPoint s x‖) :
    Germ u (fun i => Lattice.direction (τ i) (σ i) h (v i) (r i)) (Lattice.direction t s h x w) := by
  have hc := ((scale ht hs hx hp).inv₀ (chartScale_pos t hp x).ne').prodMk_nhds hr.neg
  simp only [probe_eq]
  have he := (coordinate_limit hs hx).prodMk_nhds hc
  exact differentiable (g := sensor h) he
    (sensor_regular (s := (atPoint s x,(chartScale t s x)⁻¹,-w)) hh hy)

theorem bounded (he : ∀ᶠ i in u, r i ∈ Icc (0:ℝ) 1) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ i in u, Units (τ i) (σ i) (v i) (r i) K := by
  have hj := ht.rexp.mul (stretch hs hx hr hp)
  have hk := scale ht hs hx hp
  have hh : Tendsto (fun i => Lattice.unitBound (τ i) (σ i) (v i) (r i))
      u (𝓝 (Lattice.unitBound t s x w)) :=
    (((tendsto_const_nhds (x := (1:ℝ))).max hx.norm).max (hs.max (hs.inv₀ hp.ne'))).max
      ((hj.max (hj.inv₀ (mul_pos (exp_pos t) (U_pos hp.le x w)).ne')).max
        (hk.max (hk.inv₀ (chartScale_pos t hp x).ne')))
  let K := max 1 (Lattice.unitBound t s x w + 1)
  refine ⟨K,le_max_left ..,?_⟩
  filter_upwards [hh.eventually_le_const ((lt_add_one _).trans_le (le_max_right 1 _)),he,
    hs.eventually_const_lt hp] with i hi hi' hs'
  change Lattice.unitBound _ _ _ _ ≤ K at hi
  simp only [Lattice.unitBound,max_le_iff] at hi
  exact ⟨hi.1.1.1,hi',hi.1.1.2,hs',hi.1.2.1,hi.1.2.2,
    hi.2.1.1,hi.2.1.2,hi.2.2.1,hi.2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
