module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Strain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full report response equals the pairing of the strain with the
report tensor, up to an error which tends to zero with the report
width. The marks stay at a fixed distance from the roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law

open Critical NonGaussian MeasureTheory QFTInfra.Foundation Filter
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Common.Stokes
open Selection.Observation.Estimate.Ward.Detector (point)
open scoped Topology
open Selection.Observation.Estimate.Ward.Radial (cell sample_eq)
open Response.Root (price_pos)

variable {ν : Grid.Law} {α κ A d ε ρ K : ℝ} {j k m : ℕ}

/-- The strain of the stream paired with a local tensor on the roots `R`. -/
def measured (ν : Grid.Law) (U : Selection.Observation.Estimate.Discrete.Raw)
    (B : Potential) (n : ℕ) (R : Finset Site) (Y : Observable) : ℝ :=
  ∑ a ∈ R, pairing ν (cell U B n a) a Y

theorem root_count {n H : ℕ} (hn : 0 < n) (hH : 0 < H) (hd : (H:ℝ)/n ≤ d)
    {R : Finset Site} (hR : R ⊆ box H) : (mesh n).val^3 * (R.card:ℝ) ≤ 27 * d^3 := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hc : (R.card:ℝ) ≤ 27 * (H:ℝ)^3 := (Nat.cast_le.mpr (Finset.card_le_card hR)).trans
    (Stress.Fixed.Gap.Screen.Flow.card_le hH)
  rw [mesh_val hn]
  calc
    _ ≤ (n:ℝ)⁻¹^3 * (27 * (H:ℝ)^3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 27 * ((H:ℝ)/n)^3 := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 3) (by norm_num)

theorem linear_measured {n : ℕ} (hn : 0 < n) (W : Grid.Window) (H : Grid.Marks)
    (h : ℝ) (B : Potential) (R : Finset Site) (Y : Observable) :
    (mesh n).val^3 * ∑ a ∈ R, pairing ν (linearArray ν W H k A B h n a) a Y =
      measured ν (Mesh.sample (Grid.Net.reading W ν H k) (fun _ => h) A n) B n R Y := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [linear_sample]
  change _ * ∫ σ, (n:ℝ)^3 * _ * Y σ ∂ν.toMeasure = _
  simp only [mul_assoc]
  rw [integral_const_mul,← mul_assoc,mesh_val hn,← mul_pow,inv_mul_cancel₀ hn',one_pow,one_mul]
  rfl

theorem corrected (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) (hu : ρ ≤ 1)
    (hK : 0 < K) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin m → Site} {R : Finset Site}, Spread ⌊ρ*n⌋₊ x R → ∀ a ∈ R, ∀ B : Potential,
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ K) → ∀ l : Fin m → Fin 2,
        |pairing ν (full ν W H k n h (depth A h) B a) a (probe z n h l x) -
          pairing ν (linearArray ν W H k A B h n a) a (probe z n h l x)| ≤ η := by
  obtain ⟨a,b,ha,hb,ho,he⟩ := free_gains hν
  obtain ⟨C,hC,hc⟩ := paired hν hp hA hρ hu m
  have hc' (j : ℕ) := price_pos W hk j (show 0 < 24*(6*K) by positivity)
  have hη' : 0 < η/(2*C) := by positivity
  have h₁ := gained ho (by positivity) ha (j := 1) (by push_cast; ring) hp hA hρ (hc' 1) hη'
  have h₂ := gained he (by positivity) hb (j := 2) (by push_cast; ring) hp hA hρ (hc' 2) hη'
  filter_upwards [h₁,h₂,hc,scales hp hA,reach_fits hp hA hρ 1] with n h₁ h₂ hc s hr
  intro h z x R hx y hy B hB l
  rw [one_mul] at hr
  have hv := regular B hK (fun i j => hB i j 3 (by decide)) (fun i j => hB i j 4 le_rfl)
  have hq := quadratic s hν W H hk hv y
  have hw := remainder s hν W H hk hv y
  have bound {X : Observable} {D : ℝ} (hX : Response.Local.Reading ν (reportBox n A h) X D)
      (hX' : Stress.Fixed.prediction X ⌊ρ*n⌋₊ ≤ η/(2*C)) :
      |pairing ν X y (probe z n h l x)| ≤ η/2 := by
    refine (hc hx y hy X hX.box.measurable (hX.box.memLp.integrable (by norm_num))
      (Stress.Fixed.dependsOn_box_mono hr hX.box.dependsOn) l).trans ?_
    refine (mul_le_mul_of_nonneg_left hX' hC.le).trans_eq ?_
    field_simp
  rw [full_pairing s hν W H hk hv y (continuous_probe z n h l x)]
  exact ((abs_add_le ..).trans (add_le_add (bound hq.1 (h₁ _ hq.1 hq.2))
    (bound hw.1 (h₂ _ hw.1 hw.2)))).trans_eq (add_halves η)

theorem linearized (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) (hu : ρ ≤ 1)
    (hd : 0 < d) (hK : 0 < K) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {N : ℕ} {x : Fin m → Site} {R : Finset Site} {B : Potential}, 0 < N → (N:ℝ)/n ≤ d →
        R ⊆ box N → Spread ⌊ρ*n⌋₊ x R →
        (∀ i j q, q ≤ 4 → ∀ w, ‖iteratedFDeriv ℝ q (B i j) w‖ ≤ K) → ∀ l : Fin m → Fin 2,
        |answer ν W H k n A h z l x B R -
          measured ν (Mesh.sample (Grid.Net.reading W ν H k) (reportScale α κ) A n) B n R
            (probe z n h l x)| ≤ η := by
  filter_upwards [corrected hν W H hk hp hA hρ hu hK m
    (show 0 < η/(27*d^3) by positivity),eventually_gt_atTop 0] with n hn hn'
  intro h z N x R B hN hd' hR hx hB l
  have hm := pow_pos (mesh n).property 3
  rw [sample_eq,← linear_measured hn' W H h B R,answer,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a ha => hn hx a ha B hB l)) hm.le).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (root_count hn' hN hd' hR) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law
end
