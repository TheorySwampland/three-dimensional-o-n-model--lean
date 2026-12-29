module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Contraction

/-! # Removing the strain average for independent velocities

Only flatness on inactive cells is needed to restrict the strain sum.
Consequently the magnetic centers play no role in fixing the velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Selection Selection.Observation.Estimate
open Ward Ward.Radial
open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh mesh_val)

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ}

open Discrete.Common
open Ward.Stream (active reading)

variable {M r k : ℕ} {w d u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}

open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
open Discrete.Cover.Increment (grid_distance)

variable {A₀ B C K Z E : ℝ} {L R : ℕ}

open Discrete (moment Raw)
open Ward.Stream (active_subset)

variable {U : Raw} {D : ℝ}
variable {b : Fin m → Point 2}

private theorem reading_change (hν : IsFreeBoundaryState betaChi ν)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : ProductControl ν A₀)
    (hw : 0 ≤ w) (e : Probe n r M w u x b A)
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
  rw [Special.reading_active hw e.region,Special.reading_active hw e.region,← Finset.sum_sub_distrib]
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

private theorem strain_error (hν : IsFreeBoundaryState betaChi ν)
    (hp : Leg.Prices ν L B) (hA : 0 < A₀) (hc : ProductControl ν A₀)
    (hw : 0 ≤ w) (e : Probe n r M w u x b A)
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

open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)
open Discrete.Cover.Increment (velocity_cost strain_cost kernel_cost eventually_grid)
open Discrete.Common.Stokes (predictionRadius)

variable {α κ ξ σ : ℝ}

theorem strain_estimated (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Mesh.Parameters α κ) (hd : 0 ≤ d) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Discrete.Change.reading
      (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d (terminal t)) ξ)
    (hm : 0 < m) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d n
      (∑ v ∈ windowBox n h, kernel n h v = 1) →
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {A : Stokes.Potential} {w : ℝ},
        0 ≤ w → Probe n r M w u x v A → ∀ l : Fin m → Fin 2,
          (z (mesh n)).val^m * |averaged ν U l x n h M A -
            reading ν (mesh n) U l x M A| ≤ error ξ t ^ p := by
  obtain ⟨A₀,hA,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := eventually_prices hν hξ hξ₁ hσ
  obtain ⟨K,hK,hK'⟩ := Stokes.kernel_mass
  obtain ⟨D,hD,hf⟩ := Stokes.contract_data hν W H hk hp hd hξ hξ₁ hσ hδ ht
  have hcost := Stream.cost_pos m
  have hC : 0 < (m:ℝ)*3*A₀*D*Stream.cost m*(K*A₀*B)^m := by positivity
  filter_upwards [hb,strain_cost hν hp hξ hξ₁ hσ hδ m hC p,
    eventually_grid hp hξ hξ₁ hσ hδ,Stokes.scale hp hd,hf] with t hs hv hg he hh
  intro n h u r M z U hmass x v A w hw e l
  have hpu : 0 < u := Real.rpow_pos_of_pos (Selection.Speed.error_pos ξ t) _
  have hsep := separation (r := Contact.width ξ (2*σ) t) (L := predictionRadius ξ σ t)
    (by unfold predictionRadius; omega) e.apart
  have hy (y) (hy : y ∈ active M r x) := (Stokes.active_distance
    (ξ := ξ) (σ := σ) (t := t) e.apart hy).2
  have hg' := (Nat.le_succ _).trans hg.2.1
  exact (strain_error hν hs hA hc hw e hsep hy hg' hg.2.2.2 hmass
    (hK' n he.positive h he.spacing ((by norm_num : (1:ℝ) ≤ 4).trans he.length))
    (z (mesh n)).property hD hpu
    (hh A (Stream.cost m*u^(-13:ℝ)) (by positivity) e.bound) l).trans hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
