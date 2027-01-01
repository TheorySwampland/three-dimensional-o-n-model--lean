module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Fixed.Vanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Adding a priced correction does not change the
fixed-curvature limit of the common profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame)
open Seam (Priced)
open scoped Topology

namespace Fixed

variable {f g : ℝ → ℝ} {C D x y a : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {γ : ℝ}

def Mark (s : Scene hν hS hp) (γ C : ℝ) (f : ℝ → ℝ → ℕ → ℝ → ℝ) :=
  s.Late fun z => Priced (C*s.size z) (2*(γ*s.depth z.L z.R z.j)) (f z.L z.R z.j)

theorem profile {u v : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hf : s.Fixed u) (hm : Mark s γ C v) (hg : 0 < γ) :
    s.Fixed (fun L R j a => u L R j a + extend (v L R j) a) := by
  intro t L R P hP hL hO hl hr hY a ha
  have h₀ := hf t L R P hP hL hO hl hr hY a ha
  have ht : Tendsto (fun i => (t i:ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop ((hl.eventually_ge_atTop 0).mono fun _ hi => sub_nonneg.mp hi) hL
  have hx := ((tendsto_scale s.initial.A.power ht hl hr).const_mul_atTop hg).const_mul_atTop
    (show (0:ℝ) < 2 by norm_num)
  obtain ⟨N,η,hη,h⟩ := hm
  let e := min η 1
  have he : 0 < e := lt_min hη one_pos
  have hs := small hP ht hl hr hY he
  have hh := (hs.const_mul C).mul_const (a^(7/4:ℝ)+1+a)
  rw [mul_zero,zero_mul] at hh
  have hv : Tendsto (fun i => extend (v (L i) (R i) (t i)) a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hO,(depth hL hl hr e).eventually_ge_atTop N,
      hL.eventually_ge_atTop 0,eventually_in hx ha] with i hi hd hj hu
    have hz : s.Valid (sample e L R t i) := ⟨⟨he,min_le_right ..⟩,hj,hi⟩
    rw [Real.norm_eq_abs]
    exact value (h _ hz hd (min_le_left ..)) hu
  simpa only [add_zero] using h₀.add hv

theorem endpoint {u v : ℝ → ℝ} (h : Scene.Endpoint C x u) (hp : Priced D (2*x) v)
    (hc : D ≤ y) (hv : ContinuousOn v (Ioi 0)) :
    Scene.Endpoint (C+y) x (fun a => u a + extend v a) := by
  have hx := one_le_exp_iff.mp (show 1 ≤ exp x by linarith only [h.deep])
  have he : 2 ≤ exp (2*x) :=
    (show 2 ≤ exp x by linarith only [h.deep]).trans (exp_le_exp.mpr (by linarith only [hx]))
  exact ⟨h.deep,Equator.Quiet.Profile.controlled_add h.bounded (control hp hc he hv),
    h.continuous.add (continuous_band hv _)⟩

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
