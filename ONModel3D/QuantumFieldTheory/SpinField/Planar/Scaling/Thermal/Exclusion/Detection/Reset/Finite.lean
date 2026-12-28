module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Reset.Reflect

/-! Four sign choices pay for forcing a common sign on at most two
active labels. The estimate is conditional on the entire finite table,
including every exterior edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Reset

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample rim signed record labels label_eq restrict)
open Colour (Leg)
open Wall (Detector)
open XY.Current (internalBonds mem_internal)
open Stress.Fixed.Gap.Arm (BondState connected)
open Stress.Fixed.Gap.Arm.Band (refl symm trans)
open scoped Classical Topology

variable {A Λ : Finset Site} {w : BondState A} {ω : Sample} {σ : SpinConfiguration 2}
  {x y z : Site} {k : Leg} {i : Fin 2} {t : ℝ} {n : ℕ}

open Stress.Fixed.Gap.Arm.Band (subtable preserve)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Delete.Single (Reflection)
open NonGaussian (betaChi)

open LayerBridge.Twist (average graphWeight continuous_graphWeight graphWeight_pos)
open Delete.Single (read continuous_read read_average field mean coord_flip)
open Stress.Fixed.Gap.Arm (kernel kernel_nonneg continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored (flip flip_preserving continuous_flip)

def term (D : Detector) (k : Leg) (t : ℝ) (n : ℕ) (φ : ℝ → ℝ)
    (w : BondState A) (σ : SpinConfiguration 2) :=
  if Two w k.1 t n then φ (score D k t n w σ) else 0

theorem continuous_term (D : Detector) (k : Leg) (t : ℝ) (n : ℕ)
    {φ : ℝ → ℝ} (hc : Continuous φ) (w : BondState A) :
    Continuous (term D k t n φ w) := by
  change Continuous (fun σ => term D k t n φ w σ)
  by_cases h : Two w k.1 t n
  · simp only [term,ite_eq_left h]
    exact hc.comp (continuous_score ..)
  · simp only [term,ite_eq_right h]
    exact continuous_const

abbrev critical : LatticeBond → ℝ := fun _ => betaChi

theorem weighted_mean (v : BondState Λ) (i : Fin 2) (H : SpinConfiguration 2 → ℝ) :
    mean Λ critical (fun σ => H σ * kernel v σ) =
      (∫ a, H (read i a) * density v i a ∂XY.product ↥Λ) /
        ∫ a, field Λ critical a ∂XY.product ↥Λ := by
  unfold mean Delete.Single.field
  rw [← read_average (Λ := Λ) (fun e => critical e.val) i (fun σ => H σ * kernel v σ)]
  simp only [LayerBridge.Twist.average, density, Delete.Single.field, critical, mul_assoc]

theorem table (hs : sites t n ⊆ A) (ha : A ⊆ Λ)
    (v : BondState Λ) (D : Detector) (k : Leg) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hp : ∀ s, 0 ≤ φ s) :
    mean Λ critical (fun σ => term D k t n φ (subtable ha v) σ * kernel v σ) ≤
      4 * mean Λ critical (fun σ => φ (D.read t n σ) * kernel v σ) := by
  rw [weighted_mean v k.1, weighted_mean v k.1, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (integral_nonneg fun a => (graphWeight_pos ..).le)
  let F (a : ↥Λ → Circle) := φ (D.read t n (read k.1 a)) * density v k.1 a
  have hf : Continuous F := ((hc.comp (D.continuous t n)).comp
    (continuous_read Λ k.1)).mul (continuous_density ..)
  have hn (a) : 0 ≤ F a := mul_nonneg (hp _) (density_nonneg ..)
  by_cases h : Two (subtable ha v) k.1 t n
  · have h' := h
    obtain ⟨x,_,y,_,hx,hy,hz⟩ := h'
    rw [← integral_four v k.1 x y hf]
    have hh : Continuous (fun a => ∑ b, F (reflect v k.1 x y b a)) :=
      continuous_finsetSum _ fun b _ => hf.comp (continuous_flip ..)
    have hi := ((continuous_term D k t n hc (subtable ha v)).comp
      (continuous_read Λ k.1)).mul (continuous_density v k.1)
    refine integral_mono (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hh.integrable_of_hasCompactSupport (.of_compactSpace _)) fun a => ?_
    by_cases hw : kernel v (read k.1 a) = 0
    · rw [density,hw,zero_mul,mul_zero]
      exact Finset.sum_nonneg fun b _ => hn _
    let b := (choice (read k.1 a) k x, choice (read k.1 a) k y)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun u => F (reflect v k.1 x y u a))
      (fun _ _ => hn _) (Finset.mem_univ b))
    have he := assign ha hs hx hy hz hw (reflection v k.1 x y b a) D
    simp only [F,density_reflect,term,ite_eq_left h,he]
  · simp only [term,ite_eq_right h,zero_mul,integral_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg hn)

def average_score (A : Finset Site) (D : Detector) (k : Leg) (t : ℝ) (n : ℕ)
    (φ : ℝ → ℝ) (σ : SpinConfiguration 2) :=
  ∑ w : BondState A, term D k t n φ w σ * kernel w σ

theorem continuous_average_score (A : Finset Site) (D : Detector) (k : Leg) (t : ℝ)
    (n : ℕ) {φ : ℝ → ℝ} (hc : Continuous φ) :
    Continuous (average_score A D k t n φ) :=
  continuous_finsetSum _ fun w _ => (continuous_term _ _ _ _ hc w).mul (continuous_kernel w)

private theorem expand (ha : A ⊆ Λ) (D : Detector) (k : Leg) (t : ℝ)
    (n : ℕ) (φ : ℝ → ℝ) (σ : SpinConfiguration 2) :
    average_score A D k t n φ σ =
      ∑ v : BondState Λ, term D k t n φ (subtable ha v) σ * kernel v σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := subtable ha)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Stress.Fixed.Gap.Arm.Band.marginal_kernel ha w σ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]

private theorem mean_sum {I : Type} [Fintype I] (Λ : Finset Site)
    (F : I → SpinConfiguration 2 → ℝ) (hc : ∀ i, Continuous (F i)) :
    mean Λ critical (fun σ => ∑ i, F i σ) = ∑ i, mean Λ critical (F i) := by
  have hi (i) (_ : i ∈ (Finset.univ : Finset I)) :
      Integrable (fun a => F i (Ring.Endpoint.spin Λ a) * Delete.Single.field Λ critical a)
        (XY.product ↥Λ) :=
    (((hc i).comp (Ring.Endpoint.continuous_spin Λ)).mul
      (continuous_graphWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [mean,LayerBridge.Twist.average,Finset.sum_mul]
  rw [integral_finsetSum _ hi, Finset.sum_div]

theorem mean_bound (hs : sites t n ⊆ A) (ha : A ⊆ Λ)
    (D : Detector) (k : Leg) {φ : ℝ → ℝ} (hc : Continuous φ) (hp : ∀ s, 0 ≤ φ s) :
    mean Λ critical (average_score A D k t n φ) ≤
      4 * mean Λ critical (fun σ => φ (D.read t n σ)) := by
  let F (v : BondState Λ) (σ : SpinConfiguration 2) :=
    term D k t n φ (subtable ha v) σ * kernel v σ
  let G (v : BondState Λ) (σ : SpinConfiguration 2) := φ (D.read t n σ) * kernel v σ
  have hF (v) : Continuous (F v) := (continuous_term _ _ _ _ hc _).mul (continuous_kernel _)
  have hG (v) : Continuous (G v) := (hc.comp (D.continuous t n)).mul (continuous_kernel _)
  have he : (fun σ => φ (D.read t n σ)) = fun σ => ∑ v, G v σ := by
    funext σ
    simp only [G, ← Finset.mul_sum, Stress.Fixed.Gap.Arm.sum_kernel, mul_one]
  rw [funext (expand ha D k t n φ), he, mean_sum Λ F hF, mean_sum Λ G hG, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => table hs ha v D k hc hp

private theorem critical_limit {F : SpinConfiguration 2 → ℝ} (h : Continuous F) :
    Tendsto (fun Λ => mean Λ critical F) atTop (𝓝 (∫ σ, F σ ∂Wall.vacuum)) := by
  have he : Ring.Lattice.coupling 1 1 betaChi = critical := by
    funext e
    simp [Ring.Lattice.coupling, critical]
  have h' := Delete.Single.tendsto_mean 1 1 NonGaussian.Threshold.betaChi_pos.le h
  rw [he, Ring.Lattice.state_critical] at h'
  exact h'

theorem vacuum_bound (hs : sites t n ⊆ A)
    (D : Detector) (k : Leg) {φ : ℝ → ℝ} (hc : Continuous φ) (hp : ∀ s, 0 ≤ φ s) :
    (∫ σ, average_score A D k t n φ σ ∂Wall.vacuum) ≤
      4 * ∫ σ, φ (D.read t n σ) ∂Wall.vacuum := by
  refine le_of_tendsto_of_tendsto (critical_limit (continuous_average_score _ _ _ _ _ hc))
    ((critical_limit (hc.comp (D.continuous t n))).const_mul _) ?_
  filter_upwards [eventually_ge_atTop A] with Λ hΛ
  exact mean_bound hs hΛ D k hc hp

end Reset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
