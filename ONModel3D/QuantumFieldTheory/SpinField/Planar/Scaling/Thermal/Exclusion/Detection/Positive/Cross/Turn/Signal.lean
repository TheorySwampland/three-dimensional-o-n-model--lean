module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Middle

/-! Pass quarter-turn invariance to and from the point wave at a
given physical time. Only the actual spin configuration is rotated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (spin)
open Delete.Exterior (PointField planeSignal)

variable {ι : Type*} {l : Filter ι} {u v : ι → Space}

theorem move (h : Tendsto (fun i => dist (u i) (v i)) l (𝓝 0))
    (hv : Tendsto (fun i => defect (v i)) l (𝓝 0)) :
    Tendsto (fun i => defect (u i)) l (𝓝 0) := by
  have ht := (Mixing.spin_near h hv).add h
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  exact (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_comm _ _).le)

variable {N p : ι → ℕ} {P : Fiber} {A : Frame P l} {K : Family N Axial.width}
  {ξ : ℝ → P.E} {a d : ℝ}

def Fixed (A : Frame P l) (x : P.E) :=
  Tendsto (fun i => defect (A.lift i x)) l (𝓝 0)

theorem smul {x : P.E} (h : Fixed A x) (c : ℝ) : Fixed A (c • x) := by
  have ht := Tendsto.const_mul ‖c‖ h
  rw [mul_zero] at ht
  simpa only [Fixed,defect,map_smul,dist_smul₀] using ht

theorem fixed (h : PointField A ξ d K) (ha : 0 < a)
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 a)) :
    Fixed A (ξ a) ↔ Tendsto (fun z => defect (planeSignal d K p z)) (atTop.curry l) (𝓝 0) := by
  have he := h a ha p hp
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  constructor
  · exact fun hu => move he (Tendsto.comp hu hs)
  intro hu s h₁
  have hh := move (he.congr fun _ => dist_comm _ _) hu
  exact (eventually_curry_iff.mp (hh h₁)).exists.choose_spec

theorem bounded (h : PointField A ξ d K) (ha : 0 < a)
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 a)) :
    ∀ᶠ z in atTop.curry l, defect (planeSignal d K p z) ≤ 2*(‖ξ a‖+1) := by
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  have ht := (h a ha p hp).add ((A.norm (ξ a)).comp hs)
  rw [zero_add] at ht
  filter_upwards [ht.eventually_le_const (lt_add_one _)] with z hz
  have hn : ‖planeSignal d K p z‖ ≤ ‖ξ a‖+1 := by
    refine le_trans ?_ hz
    simpa only [dist_zero_right,Function.comp_apply] using
      dist_triangle (planeSignal d K p z) (A.lift z.2 (ξ a)) 0
  rw [defect,dist_eq_norm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add ((spin.norm_map _).trans_le hn) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
