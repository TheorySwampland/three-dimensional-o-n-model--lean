module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Signal

/-! Uniform prediction at a separated exterior word. Only the number
of spins affects the exponent of the ratio of the two radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction MeasureTheory
open Thermal.Dose.Transport (magnet magnet_pos)
open Response (mesh)

variable {ν : Mesh.Grid.Law}

theorem prediction_bound (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n L : ℕ} {h : ℝ} {X : Observable}
      {x : Fin m → Site} {a : Site},
      2 ≤ L → L ≤ n → 0 < h → 1 ≤ (n:ℝ)*h → 9*((n:ℝ)*h) ≤ L →
      (∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i - x j‖) →
      (∀ i, 24*(L:ℝ) ≤ ‖a - x i‖) →
      Measurable X → Integrable X ν.toMeasure → DependsOn X (box L : Set Site) →
      ∀ l : Fin m → Fin 2,
      |pairing ν X a (probe (varianceUnit ν (Threshold.twoPoint_nonneg hν)) n h l x)| ≤
        C * ((n:ℝ)/L)^m * prediction X L := by
  obtain ⟨A,D,hA,hD,hs⟩ := separated hν
  obtain ⟨B,hB,hb⟩ := normalized hν
  obtain ⟨F,hF,hf⟩ := kernel_mass
  refine ⟨A * (F*D*B)^m, by positivity,?_⟩
  intro n L h X x a hL hl hh hℓ hfit hx hy hm hi hX l
  have hn : 0 < n := by omega
  let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
  let Z := (z (mesh n)).val
  let T := ∑ w ∈ windowBox n h, |kernel n h w|
  have hZ : 0 < Z := (z (mesh n)).property
  have hT : 0 ≤ T := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h₁ (v) (hv : v ∈ grid m n h) :
      |moment ν l (x+v) X a| ≤ A * prediction X L * (D * magnet ν L)^m := by
    obtain ⟨hv₁,hv₂⟩ := grid_distance hℓ hL hfit hx hy hv
    exact hs hL hv₁ hv₂ hm hi hX l
  have hp := prediction_nonneg X L
  have ht : T ≤ F := hf n hn h hh hℓ
  have hu : Z * magnet ν L ≤ B * ((n:ℝ)/L) := hb (by omega) hl
  have hmag := magnet_pos hν (show 0 < L by omega)
  refine (pairing_bound hν hi z hn hh hℓ l x a h₁).trans ?_
  calc
    _ = A * prediction X L * (T * D * (Z * magnet ν L))^m := by
      change (T*Z)^m * _ = _
      rw [mul_left_comm,← mul_pow]
      ring
    _ ≤ A * prediction X L * (F * D * (B * ((n:ℝ)/L)))^m := by gcongr
    _ = _ := by rw [← mul_assoc (F*D),mul_pow]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
