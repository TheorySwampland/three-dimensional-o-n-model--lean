module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Identified.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Radius

/-! The ordinary upper price itself forces enough separation to apply the wired four-point comparison at a smaller dyadic radius. A bounded number of initial radii is handled by the unit bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge Arrival
open Thermal.Ring (identify)
open Ring.Patch (oneRoot)
open Current.Twist.Row.Label
open Current.Twist.Row.Label.Diagonal (density_larger)
open Critical (slidingConstant slidingConstant_pos mem_box_norm)
open Scaling.Collision.Fusion (B)
open XY (freeState)

namespace Identified

variable {F ρ e J : ℝ}

theorem far (hρ : 0 ≤ ρ) (hh : ρ < 3) (hF : 1 ≤ F) (hJ : 0 < J) (he : 0 < e) :
    ∃ d ≥ (8:ℕ), ∀ (β : Band) (j : ℕ), d ≤ j →
      Charge.Regular (B (freeState β)) (-ρ) F (2^j) →
      ∀ x y : Site, spinTwoPoint (freeState β) (x-y) ≤ J * (e * level β (2^j)^2) →
        y-x ∉ box (2^(j-d)) := by
  obtain ⟨C,hC,h⟩ := Compare.density_le hρ hh hF
  obtain ⟨d,hd,h₁⟩ := Compare.gain (by positivity : 0 < J*e*C+1)
  refine ⟨d,hd,?_⟩
  intro β j hj hr x y hxy hin
  have hx : x-y ∈ box (2^(j-d)) := by rwa [mem_box_norm,norm_sub_rev,← mem_box_norm]
  have hν := Return.Active.band β
  have hv := h₁ hν j hj (x-y) (Critical.Cut.box_subset (by omega) hx)
  have hb := hν.axial_pos (2^j)
  have hu : level β (2^j)^2 ≤ C * NonGaussian.Threshold.axial (freeState β) (2^j) := by
    rw [level_sq (in_band β.property)]
    exact h β j hr
  have ht := hv.trans (hxy.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu he.le) hJ.le))
  linarith only [ht,hb]

theorem price (ht : Current.BoundedTwist) :
    ∃ H ≥ (1:ℕ), ∀ {ρ F J e : ℝ}, 2 ≤ ρ → ρ < 3 → 1 ≤ F → 0 < J → 0 < e →
    ∃ K ≥ 2*J, ∀ (β : Band) (i j : ℕ), j ≤ i → Weak.Peak β i →
      Charge.Regular (B (freeState β)) (-ρ) F (2^j) →
      ∀ (N : ℕ) (S : Finset ↥(box N)) (z : Site) (P : Site → ↥(box N)),
      (∀ u ∈ box (3*2^i), (P u).val = z + u) →
      (∀ u ∈ box (3*2^i), ∀ y ∈ S, (↑(H*2^i:ℕ):ℝ) ≤ 4 * ‖y.val - (P u).val‖) →
      ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
      ∀ x ∈ box (3*2^i), ∀ u ∈ box (3*2^i), ∀ v ∈ box (3*2^i),
      let m := e * level β (2^j) ^ 2
      let b := B (freeState β) (2^j)
      spinTwoPoint (freeState β) (x-u) ≤ J*m →
      spinTwoPoint (freeState β) (x-v) ≤ J*m →
      fourPoint (freeState β) x x u v ≤ J*m*b →
      four (identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot S))
        (some (P u)) (some (P v)) (some (P x)) (some (P x)) q ≤ K*m*b := by
  obtain ⟨H,hH,hu⟩ := Exterior.cover ht
  refine ⟨H,hH,?_⟩
  intro ρ F J e hρ hh hF hJ he
  have hρ₀ := zero_le_two.trans hρ
  obtain ⟨d,hd,hg⟩ := far hρ₀ hh hF hJ he
  obtain ⟨M,_,hb⟩ := bounded he d
  let D := constant ρ F d
  have hD : 1 ≤ D := constant_one hρ₀ hF _
  obtain ⟨A,hA,ha⟩ := hu hρ hh hD
  let T := J + A * D * slidingConstant / e
  let K := max (2*J) (max M T)
  refine ⟨K,le_max_left ..,?_⟩
  intro β i j hij hp hr N S z P hP hs q hq x hx u hu v hv m b h₁ h₂ h₃
  have hν := Return.Active.band β
  have hm : 0 ≤ m := mul_nonneg he.le (sq_nonneg _)
  have hb' : 0 ≤ b := (hν.amplitude_pos _).le
  rcases le_total j d with hj|hj
  · have hsmall : M ≤ K := le_trans (le_max_left ..) (le_max_right ..)
    exact le_trans (Sector.residual_le_one _ hq _ _) ((hb β j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hm) hb'))
  have hnear : j-d+1 ≤ j := by omega
  have h₄ : 2^j ≤ (2:ℕ)^d * 2^(j-d+1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨ht',hr'⟩ := restrict hρ₀ β (by positivity : 0 < (2:ℕ)^(j-d+1))
    (Nat.pow_le_pow_right (by decide) hnear) h₄ hF hr
  have hh₀ := hg β j hj hr x
  have hf := ha β i (j-d) (hnear.trans hij) hp hr' N S z P hP hs q hq x hx u hu v hv
    (hh₀ u h₁) (hh₀ v h₂)
  rw [Return.Label.center hν (P x).val (P u).val (P v).val,hP _ hx,hP _ hu,hP _ hv,
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← Return.Label.center hν x u v] at hf
  have hdeep : Packing.density β i ≤ slidingConstant * level β (2^j) ^ 2 := by
    rw [level_sq (in_band β.property)]
    exact density_larger (s := 2^j) (t := 2^i) β (by positivity) (Nat.pow_le_pow_right (by decide) hij)
  have h₅ : T ≤ K := le_trans (le_max_right ..) (le_max_right ..)
  have h₆ := mul_le_mul (mul_le_mul_of_nonneg_left ht' hA.le) hdeep
    (Packing.density_pos (in_band β.property) i).le
    (mul_nonneg hA.le (mul_nonneg (zero_le_one.trans hD) hb'))
  refine hf.trans ((add_le_add h₃ h₆).trans ?_)
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅ hm) hb')
  change J*m*b + A * (D*b) * (slidingConstant * level β (2^j)^2) = T*m*b
  unfold T m
  field_simp

end Identified
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
