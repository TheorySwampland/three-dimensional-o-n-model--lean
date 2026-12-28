module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Auxiliary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Left
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple.Right
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Determinant

/-! Exchange a far label against a background containing both near
negative centers. The determinant lower bound absorbs the cost of the
background dipole. Each of the four receivers leaves the same scale
after applying the price bound for the ordinary pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

open Collision (State)
open Collision.Fusion Collision.Fusion.Estimate Collision.Fusion.Estimate.Triple

open NonGaussian
open NearLeg.Label (zone fee rate)
open NearLeg.Mirror (tip)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Bridge.Arm (labels_cons labels_nil legSum_cons legSum_nil)

variable {ν : State} {j M s k : ℕ} {K a b d m C D : ℝ} {x u v y z w p : Site}

private theorem determinant (hν : Active ν) (x y w p : Site) :
    twoPoint ν (x-w) * twoPoint ν (p-y) - twoPoint ν (p-w) * twoPoint ν (x-y) ≤
      Dipole.corr ν (background x y w p) := by
  obtain ⟨β,hb,rfl⟩ := hν
  rw [background, ← Dipole.corr_inv, inv_div, mul_comm (evaluation x)]
  exact (le_abs_self _).trans (Bridge.fourPoint_determinant hb.1.le w y p x)

/-- The auxiliary radius is chosen small enough that the crossed
product consumes at most half the main term of the determinant. -/
private theorem background_lower (hν : Active ν)
    (g : Layout j M s u v y z w) (hK : 0 < K) (ha : 0 < a)
    (h : RightData ν (far (2^j)) u y w (tip s 0 y) K a b (Threshold.axial ν s) m)
    (hdrop : 2 * K^2 * Threshold.axial ν (M*s) ≤ Threshold.axial ν s) :
    a * Threshold.axial ν s / (2*K) ≤
      Dipole.corr ν (background (far (2^j)) y w (tip s 0 y)) := by
  have hg := g.location.spread y (by simp) w (by simp)
    (by have := g.nodup; simp at this; tauto)
  have hp : zone s y (tip s 0 y) := .inr ⟨0,rfl⟩
  have hw : zone s w w := .inl rfl
  have hf := Return.Label.magnetic hν (hp.cross hw hg)
  have hu := mul_le_mul hf (h.upper y (by simp))
    (hν.twoPoint_nonneg _) (hν.axial_nonneg _)
  have hs : twoPoint ν (tip s 0 y-w) * twoPoint ν (far (2^j)-y) ≤
      a * Threshold.axial ν s / (2*K) := by
    refine hu.trans ((le_div_iff₀ (by positivity : 0 < 2*K)).mpr ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hdrop ha.le)
  refine le_trans ?_ (determinant hν _ _ _ _)
  rw [Return.Label.tip_axial hν]
  refine le_trans ?_ (sub_le_sub
    (mul_le_mul_of_nonneg_right (h.lower w (by simp)) (hν.axial_nonneg _)) hs)
  field_simp
  exact le_of_eq (by ring)

private theorem exchange_sum (hν : Active ν) (x u v y z w p : Site) :
    triple ν x u v y z w * Dipole.corr ν (background x y w p) ≤
      first ν x u v y z w w * second ν x y w p w +
      (first ν x u v y z w y * second ν x y w p y +
      (first ν x u v y z w u * second ν x y w p u +
       first ν x u v y z w p * second ν x y w p p)) := by
  have h := hν.corr_leg (word x u v y z w) (background x y w p) x [z,z,v] [w,y,u,p]
    (by
      simp only [word, background, labels_cons, labels_nil, mul_one]
      apply Additive.ofMul.injective
      simp only [ofMul_div, ofMul_mul, ofMul_pow]
      abel)
  simp only [legSum_cons, legSum_nil, add_zero] at h
  exact h

private theorem total (hν : Active ν)
    (hK : 0 < K) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hm : 0 < m)
    (hC : 0 < C) (hD : 0 < D) (hprice : b*d ≤ a*m)
    (hl : a*d/(2*K) ≤ Dipole.corr ν (background x y w p))
    (h₁ : (∀ t ∈ [w,y], first ν x u v y z w t ≤ C * (K*a) * d * m^2) ∧
      first ν x u v y z w u ≤ C * (K*a) * m^3 ∧
      first ν x u v y z w p ≤ C * (K*a) * d * m^3)
    (h₂ : (∀ t ∈ [w,y], second ν x y w p t ≤ D * (b^2 * d + a * b * m)) ∧
      second ν x y w p u ≤ D * a * b * d ∧
      second ν x y w p p ≤ D * a * b) :
    triple ν x u v y z w ≤ 12 * K^2 * C * D * (a*b) * m^3 := by
  have hs : b^2 * d ≤ a*b*m :=
    le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hprice hb.le).trans_eq (by ring))
  have hn (t : Site) : 0 ≤ second ν x y w p t := hν.corr_nonneg _
  have hw (t : Site) (ht : t ∈ [w,y]) := mul_le_mul (h₁.1 t ht)
    ((h₂.1 t ht).trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) hD.le))
    (hn t) (by positivity)
  have hu := mul_le_mul h₁.2.1 h₂.2.1 (hn u) (by positivity)
  have hp := mul_le_mul h₁.2.2 h₂.2.2 (hn p) (by positivity)
  have hsum := add_le_add (hw w (by simp)) (add_le_add (hw y (by simp)) (add_le_add hu hp))
  apply le_of_mul_le_mul_right _ (show 0 < a*d/(2*K) by positivity)
  refine (mul_le_mul_of_nonneg_left hl (show 0 ≤ triple ν x u v y z w from
    hν.corr_nonneg _)).trans ((exchange_sum hν x _ _ _ _ _ _).trans (hsum.trans_eq ?_))
  field_simp
  ring

theorem exchange_at (ρ : Slope) (K : ℝ) (hK : 1 ≤ K) :
    ∃ E : ℝ, 0 < E ∧ ∀ {ν : State}, Active ν → ∀ {j k M : ℕ} {u v y z w : Site} {m : ℝ}
      (g : Layout j M (2^k) u v y z w), OuterAt ρ ν j K → k ≤ j → 0 < m →
      NearLeg.width ν ρ.val k ≤ m →
      B ν (2^j) * Threshold.axial ν (2^k) ≤ A ν (2^j) * m →
      2 * K^2 * Threshold.axial ν (M * 2^k) ≤ Threshold.axial ν (2^k) →
      NearLeg.Label.Estimate ν g.location.domain
        (fee ν (2^k) (far (2^j)) (K * A ν (2^j))) (rate ν (2^k)) m 3 →
      triple ν (far (2^j)) u v y z w ≤ E * (A ν (2^j) * B ν (2^j)) * m^3 := by
  obtain ⟨C,hC,hleft⟩ := left
  obtain ⟨D,hD,hright⟩ := right K hK
  have hp := zero_lt_one.trans_le hK
  refine ⟨12 * K^2 * C * D, by positivity, ?_⟩
  intro ν hν j k M u v y z w m g ho hk hm hw hd hdrop he
  have ha := hν.A_pos (by positivity : 0 < (2:ℕ)^j)
  have hb := hν.amplitude_pos (2^j)
  have hs := hν.axial_pos (2^k)
  have hinfo := rightData_at ρ g hν ho hK hk hw
  exact total hν hp ha hb hs hm hC hD hd (background_lower hν g hp ha hinfo hdrop)
    (hleft hν (mul_pos hp ha).le g.nodup g.avoid g.location he)
    (hright hν ha hb hs hm hinfo)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple
