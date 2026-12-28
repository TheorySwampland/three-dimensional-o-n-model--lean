module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Field

/-! On each unit vector a scalar energy and one overlap of the
actual lattice transition certify a fixed time displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (RegularHeat Advances transition)
open Delete.Exterior (Motion System)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {x : P.E}
  {d b : ℝ} {k J : ℕ}

def evolved (A : Frame P l) (N : ι → ℕ) (k : ℕ) (x : P.E) (i : ι) : Space :=
  (transition ^ (k * N i)) (A.lift i x)

structure Probe (A : Frame P l) (G : Motion P) (N : ι → ℕ) (k : ℕ) (d : ℝ) (x : P.E) : Prop where
  energy : Tendsto (fun i => ‖evolved A N k x i‖^2) l (𝓝 ((((k:ℝ)+1)^(-d))^2))
  overlap : Tendsto (fun i => ⟪evolved A N k x i,A.lift i (G.L ((k:ℝ)+1) x)⟫_ℝ)
    l (𝓝 (((k:ℝ)+1)^(-d)))

theorem Probe.strong (hp : Probe A G N k d x) (hx : ‖x‖ = 1) :
    Advances A A (fun i => k * N i) x (((k:ℝ)+1)^(-d) • G.L ((k:ℝ)+1) x) := by
  let c := ((k:ℝ)+1)^(-d)
  let y := c • G.L ((k:ℝ)+1) x
  have hy : ‖y‖ = c := by
    unfold y
    rw [norm_smul,G.scale_norm (by positivity),hx,mul_one,
      Real.norm_of_nonneg (by unfold c; positivity)]
  have hv := A.norm y
  rw [hy] at hv
  refine saturation hp.energy hv ?_
  have ht := hp.overlap.const_mul c
  rw [show c * (((k:ℝ)+1)^(-d)) = c^2 from (sq _).symm] at ht
  refine ht.congr fun i => ?_
  rw [map_smul,real_inner_smul_right]
  rfl

theorem Probe.step_eq [l.NeBot] (hp : Probe A G N k d x) (hx : ‖x‖ = 1)
    (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P) (hk : 0 < k) :
    step G (k:ℝ) x = ((k:ℝ)+1)^(-d) • G.L ((k:ℝ)+1) x := by
  refine unique (transfer h hn hh (by positivity) ?_ _) (hp.strong hx)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
