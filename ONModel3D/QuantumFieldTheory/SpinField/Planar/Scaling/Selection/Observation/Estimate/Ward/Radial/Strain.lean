module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Data

/-! # Removal of the magnetic average from the physical strain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ}

open Discrete.Common
open Discrete.Common.Stokes (factor probe pairing linearArray full)
open Ward.Stream (active reading Experiment)

variable {M r k : ℕ} {w d u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}

open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
open Discrete.Cover.Increment (grid_distance)

variable {A₀ B C K Z E : ℝ} {L R : ℕ}

open Discrete (moment Raw)
open Ward.Stream (active_subset reading_active)

variable {U : Raw} {D : ℝ}

def cell (U : Raw) (A : Stokes.Potential) (n : ℕ) (y : Site) : Observable :=
  fun ω => contraction (Stress.strain (Stokes.velocity A) (Detector.point (mesh n) y)) (U ω)

def Controlled (U : Raw) (A : Stokes.Potential) (n L : ℕ) (D : ℝ) :=
  ∀ y, IsBoundedObservable (cell U A n y) ∧ DependsOn (cell U A n y) (box L : Set Site) ∧
    prediction (cell U A n y) L ≤ D / (L:ℝ)^3

theorem reading_change (hν : IsFreeBoundaryState betaChi ν)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : ProductControl ν A₀)
    (hw : 0 ≤ w) (e : Experiment n r M w u x A)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hy : ∀ y ∈ active M r x, ∀ i, 24*(L:ℝ) ≤ ‖y-x i‖)
    (hr : R ≤ L) {v : Fin m → Site} (hv : ∀ i, v i ∈ box R)
    (hD : 0 < D) (hu : Controlled U A n L D) (l : Fin m → Fin 2) :
    |reading ν (mesh n) U l (x+v) M A - reading ν (mesh n) U l x M A| ≤
      (box M).card * ((m:ℝ) * 3 * R * (A₀ * (D/(L:ℝ)^3) * (A₀ * (B * magnet ν L))^m / L)) := by
  have hB := hp.positive
  have hL : 0 < L := by have := hp.large; omega
  have hmag := magnet_pos hν hL
  let T := (m:ℝ) * 3 * R * (A₀ * (D/(L:ℝ)^3) * (A₀ * (B * magnet ν L))^m / L)
  have hT : 0 ≤ T := by unfold T; positivity
  rw [reading_active hw e.region,reading_active hw e.region,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ active M r x, T := by
      refine Finset.sum_le_sum fun y hxy => ?_
      obtain ⟨hb,hs,hd⟩ := hu y
      refine (hp.single_move hν hA hc hx (hy y hxy) hb hs hr hv l).trans ?_
      unfold T
      gcongr
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card (active_subset M r x))) hT

theorem strain_error (hν : IsFreeBoundaryState betaChi ν)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : ProductControl ν A₀)
    (hw : 0 ≤ w) (e : Experiment n r M w u x A)
    (hx : ∀ i j, i ≠ j → 24*(L:ℝ) ≤ ‖x i-x j‖)
    (hy : ∀ y ∈ active M r x, ∀ i, 24*(L:ℝ) ≤ ‖y-x i‖)
    (hr : R ≤ L) (hg : ∀ v ∈ grid m n h, ∀ i, v i ∈ box R)
    (hs : ∑ v ∈ windowBox n h, kernel n h v = 1)
    (hk : ∑ v ∈ windowBox n h, |kernel n h v| ≤ K) (hZ : 0 < Z)
    (hD : 0 < D) (hp₀ : 0 < u)
    (hu : Controlled U A n L (D*(Stream.cost m*u^(-13:ℝ)))) (l : Fin m → Fin 2) :
    Z^m * |averaged ν U l x n h M A - reading ν (mesh n) U l x M A| ≤
      ((m:ℝ)*3*A₀*D*Stream.cost m*(K*A₀*B)^m) * (Z*magnet ν L)^m *
        ((box M).card * (R:ℝ) * u^(-13:ℝ) / (L:ℝ)^4) := by
  have hB := hp.positive
  have hL : 0 < L := by have := hp.large; omega
  have hmag := magnet_pos hν hL
  have hcost := Stream.cost_pos m
  have hd : 0 < D*(Stream.cost m*u^(-13:ℝ)) := by positivity
  refine (mul_le_mul_of_nonneg_left
    (average_error (fun v => reading ν (mesh n) U l (x+v) M A) (reading ν (mesh n) U l x M A) hs hk ?_
      (fun v hv => reading_change hν hp hA hc hw e hx hy hr (hg v hv) hd hu l))
      (pow_nonneg hZ.le _)).trans_eq ?_
  · positivity
  simp only [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
