module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Split

/-! Splitting the measured pair leaves the magnetic insertion on
the near side. The distant leg contains only the original one-point
wave, even for the quarter-averaged source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Topology InnerProductSpace
open Wall (Observable Pair vacuum)
open Mixing (average averaged average_dual orbit_eq borel_wave)
open Wall.Separation (fieldMeasure)
open Wall.Separation.Distance (Ball)
open Delete.Exterior (PointField planeSignal split_value)
open Selection.Threshold (Fiber)
open Axial (shifted)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {K : Family N Axial.width}
  {P : Fiber} {A : Frame P l} {ξ : ℝ → P.E} {d t y : ℝ} {F : ι → Observable}

def value (F : ι → Observable) (Q : ℝ × ℕ × ι → Pair) (y : ℝ) (z : ℕ × ι) : ℝ :=
  ∫ σ, F z.2 σ ∂(fieldMeasure (averaged (Q (y,z)))).toMeasure

theorem split {z : ℕ × ι} {Q : ℝ × ℕ × ι → Pair}
    (hf : Ball ⌊t*N z.2⌋₊ (F z.2)) (hs : 1 ≤ size (Axial.width z.1) (N z.2))
    (hK : DependsOn (point d K z) (box ⌊t*N z.2⌋₊ : Set Site))
    (hp : ⌊t*N z.2⌋₊ < ⌊y*N z.2⌋₊)
    (hx : ∀ σ, (Q (y,z)).X σ = Axial.width z.1 ^ (-d) * sample K z.1 z.2 σ)
    (hy : ∀ σ, (Q (y,z)).Y σ = y^(2*d) * shifted N K d y z.1 z.2 σ) :
    value F Q y z = y^(2*d) * ⟪vector K d t F z,
      planeSignal d K (fun i => ⌊y*N i⌋₊ - ⌊t*N i⌋₊) z⟫_ℝ := by
  have he : (Q (y,z)).X = point d K z := ContinuousMap.ext hx
  rw [value,Average.expectation]
  change (∫ σ, (F z.2 * average (Q (y,z)).X) σ * average (Q (y,z)).Y σ ∂vacuum) = _
  rw [he,average_dual (.of_continuous (F z.2 * average (point d K z)).continuous),orbit_eq]
  have ha := split_value (K := K) (r := fun i => ⌊t*N i⌋₊) (p := fun i => ⌊t*N i⌋₊)
    (y := y) (d := d) (i := z.2) (.of_continuous (slot (F z.2) (point d K z)).continuous)
    (slot_support hf hK) le_rfl hp hs
  rw [borel_wave] at ha
  rw [vector,← ha,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [hy,mul_left_comm]
  rfl

theorem bound (hk : PointField A ξ d K) (hn : Tendsto N l atTop) (ht : 0 < t)
    (hf : Test l N t F) :
    ∀ᶠ z : ℕ × ι in atTop.curry l, ‖vector K d t F z‖ ≤ ‖ξ t‖ + 1 := by
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  have he := hk t ht _ (Delete.Exterior.radius_limit hn ht)
  have hu := he.add ((A.norm (ξ t)).comp hs)
  rw [zero_add] at hu
  filter_upwards [hs.eventually hf,support d K hn ht,hu.eventually_le_const
    (lt_add_one _)] with z hF hZ hz
  have hp (σ) : 0 ≤ point d K z σ :=
    mul_nonneg (Real.rpow_nonneg (Axial.width_pos _).le _) (sample_nonneg _ _ _ _)
  refine (slot_bound hF hZ.2 hp).trans (le_trans ?_ hz)
  rw [point,Mixing.wave_smul]
  simpa only [dist_zero_right,planeSignal,comp_apply] using
    dist_triangle (planeSignal d K (fun i => ⌊t*N i⌋₊) z) (A.lift z.2 (ξ t)) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase
end
