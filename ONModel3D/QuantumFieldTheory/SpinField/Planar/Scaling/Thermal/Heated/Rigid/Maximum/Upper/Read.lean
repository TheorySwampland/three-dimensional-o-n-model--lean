module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Upper.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Expect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Four

/-! The two-leg estimate bounds the remote covariance by the prediction norm of the central test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Detect (prediction)

theorem Remote.reader (h : Remote T a b) (hT : 1 ≤ T) (hμ : Row β μ) :
    Reader β T (outer μ (dipole a b)) := by
  have he (x : Site) (hx : 16 * (T:ℝ) ≤ ‖x‖) : x ∈ (box T : Set Site)ᶜ := by
    intro hh
    have h₀ : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith only [hx,mem_box_norm.mp hh,h₀]
  refine outer_reader hμ fun σ τ hs => ?_
  change XY.re (XY.point (σ a) / XY.point (σ b)) = XY.re (XY.point (τ a) / XY.point (τ b))
  rw [hs _ (he a h.first),hs _ (he b h.second)]

theorem Remote.mixed (h : Remote T a b) (hμ : Row β μ) (hC : 0 ≤ C)
    (hc : ∀ V, Insertion.Interior β V C μ) (hR : 0 < R) (hr : R ≤ T)
    {X : Observable} (hX : Continuous X) (hx : DependsOn X (box R : Set Site)) :
    |∫ σ, X σ * cosine (dipole a b) σ ∂μ.toMeasure| ≤
      2 * C^3 * reach β T^2 * prediction β X R := by
  let f (j : Fin 2) (σ : SpinConfiguration 2) := X σ * (σ a).val j * (σ b).val j
  have hcoord (x : Site) (j : Fin 2) : Continuous fun σ : SpinConfiguration 2 => (σ x).val j := by
    fun_prop
  have hf (j) : Continuous (f j) := (hX.mul (hcoord a j)).mul (hcoord b j)
  have he (σ) : X σ * cosine (dipole a b) σ = ∑ j, f j σ := by
    have hh := Heat.Kernel.dot (a,b) σ
    rw [Heat.Kernel.realPair_eq] at hh
    change cosine (dipole a b) σ = ∑ j : Fin 2, (σ a).val j * (σ b).val j at hh
    rw [hh,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp only [he]
  rw [integral_finsetSum _ (fun j _ => (hf j).integrable_of_hasCompactSupport
    (.of_compactSpace _)),Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (h.component hμ hC hc hR hr hX hx 0)
    (h.component hμ hC hc hR hr hX hx 1)).trans_eq (by ring))

theorem Remote.strong (h : Remote T a b) (hμ : Row β μ) (hC : 0 ≤ C)
    (hc : ∀ V, Insertion.Interior β V C μ) (hR : 0 < R) (hr : R ≤ T)
    (hB : 0 ≤ B) (hb : Bounded β (fun X => ∫ σ, X σ ∂μ.toMeasure) R B)
    (hD : 0 ≤ D) (hp : 0 < readCharge μ (dipole a b))
    (hd : reach β T ^ 2 ≤ D * readCharge μ (dipole a b)) :
    Strong β 128 (outer μ (dipole a b)) R (2*C^3*D+B) := by
  intro X hX hx
  have ht := Detect.prediction_nonneg (β := β) X R
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Truncate.prediction_le_high β R (by decide : 0 < 128) hX) (by positivity))
  rw [outer,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (hb X hX hx))
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (h.mixed hμ hC hc hR hr hX hx).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 2*C^3)) ht).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
