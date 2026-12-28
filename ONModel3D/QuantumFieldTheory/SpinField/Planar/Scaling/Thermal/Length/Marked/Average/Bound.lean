module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Exchange.Point
import Mathlib.Tactic.LinearCombination

/-! Average the signed excess before applying the second moment.
A single pair of remote legs works for the entire near-end sample.
Both possible near-end measures are dominated by the same cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average

open Critical NonGaussian
open Bridge (fourPoint)
open Return (Active)
open Collision (State)
open Collision.Fusion (A B M Window)
open Marked.Geometry (Patch remote mem_remote)

private theorem gain {a b s v c δ K L t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hc : 0 < c) (hd : 0 < δ)
    (hk : 0 < K) (hl : 0 < L) (ht : 0 ≤ t) (hv : δ*s ≤ v)
    (h : c * (s*a^2) * b * v ≤ Real.sqrt (t * (v * K * a^2 * (s*b)^2)) + L * t * b * v) :
    (c^2 / (K/δ + 2*c*L)) * (s*a^2) ≤ t := by
  have hp := (mul_pos hd hs).trans_le hv
  let z := Real.sqrt (t * (v*K*a^2*(s*b)^2))
  have hz : z^2 ≤ (K/δ) * t * (s*a^2) * (b*v)^2 := by
    unfold z
    rw [Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ hd
    calc
      _ = (δ*s) * (v*K*t*s*a^2*b^2) := by ring
      _ ≤ v * (v*K*t*s*a^2*b^2) := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = _ := by field_simp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (s*a^2)*(b*v)^2 by positivity)
  change c * (s*a^2) * b * v ≤ z + L * t * b * v at h
  have hj := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (c * (s*a^2) * b * v) by positivity)
  linear_combination hj + hz + sq_nonneg (z - c * (s*a^2) * b * v)

variable {ν : State} {r R : ℕ} {x z u : Site} {U V Y : Finset Site}
    {δ c C K L Z : ℝ}

/-- Upper estimate after summing over the designated near endpoint.
Only the signed excess occurs on the left. -/
def ExcessBound (ν : State) (x z u : Site) (V Y : Finset Site) (r R : ℕ) (Z : ℝ) : Prop :=
  (∑ v ∈ V, ∑ y ∈ Y, Exchange.excess ν x z u v y) ≤
    Real.sqrt ((∑ v ∈ V, fourPoint ν x z u v) *
      ((V.card:ℝ) * Z * A ν R^2 * ((r:ℝ)^3 * B ν r)^2))

private theorem lower (hν : Active ν) (hr : 0 < r) (hR : 0 < R)
    (hc : 0 < c) (hC : 0 < C)
    (hs : c * (r:ℝ)^3 * (A ν R * B ν R) ≤ ∑ y ∈ Y, fourPoint ν x z y y)
    (he : A ν R * B ν r ≤ C * (A ν r * B ν R)) :
    c / (4*C) * ((r:ℝ)^3 * A ν R^2) * B ν r ≤
      A ν r * (∑ y ∈ Y, fourPoint ν x z y y) / 4 := by
  have ha := hν.A_pos hr
  have hA := hν.A_pos hR
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs ha.le)
    (by norm_num : (0:ℝ) ≤ 4))
  calc
    _ = c * (r:ℝ)^3 * A ν R / (4*C) * (A ν R * B ν r) := by ring
    _ ≤ c * (r:ℝ)^3 * A ν R / (4*C) * (C * (A ν r * B ν R)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

def cost (c C δ Z L : ℝ) : ℝ :=
  (c/(4*C))^2 / (Z/δ + 2 * (c/(4*C)) * (L/4))

private theorem row (hν : Active ν) (hr : 0 < r) (hR : 0 < R)
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (hk : 1 ≤ K) (hl : 0 < L) (hz' : 0 < Z)
    (h : Patch ν r R δ K L U V Y) (hx : x ∈ remote R)
    (hs : c * (r:ℝ)^3 * (A ν R * B ν R) ≤ ∑ y ∈ Y, fourPoint ν x z y y)
    (he : A ν R * B ν r ≤ C * (A ν r * B ν R))
    (hu : u ∈ U) (hex : ExcessBound ν x z u V Y r R Z) :
    cost c C δ Z L * ((r:ℝ)^3 * A ν R^2) ≤
      ∑ v ∈ box (5*r/2), fourPoint ν x z u v := by
  let T := ∑ v ∈ box (5*r/2), fourPoint ν x z u v
  have ht : 0 ≤ T := Finset.sum_nonneg fun _ _ => nonneg hν _ _ _ _
  have hb : 0 < B ν r := hν.amplitude_pos _
  have ha := hν.A_pos hR
  have hq := Critical.Cut.box_subset (show r/4 ≤ 5*r/2 by omega)
  have hv : (∑ v ∈ V, fourPoint ν x z u v) ≤ T :=
    Finset.sum_le_sum_of_subset_of_nonneg (h.right.trans hq) (fun _ _ _ => nonneg hν _ _ _ _)
  have hy : (∑ y ∈ Y, fourPoint ν x z u y) ≤ T :=
    Finset.sum_le_sum_of_subset_of_nonneg (h.near.trans hq) (fun _ _ _ => nonneg hν _ _ _ _)

  have hsum (v) (hvv : v ∈ V) :
      c / (4*C) * ((r:ℝ)^3 * A ν R^2) * B ν r ≤
        (∑ y ∈ Y, Exchange.excess ν x z u v y) + L / 4 * T * B ν r := by
    have hp := Finset.sum_le_sum (s := Y) fun y hy' =>
      Exchange.point (x' := z) hν hr hk (h.gap u hu v hvv) (h.compare x hx u hu y hy')
        (h.gain v hvv y hy') (h.error x hx v hvv y hy')
    rw [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hp
    refine (lower hν hr hR hc hC hs he).trans (hp.trans (add_le_add le_rfl ?_))
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by ring)
  have hp := Finset.sum_le_sum hsum
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    mul_comm (V.card:ℝ) _,mul_comm (V.card:ℝ) _] at hp
  refine gain (s := (r:ℝ)^3) (c := c/(4*C)) (L := L/4) ha hb (by positivity) (by positivity) hd hz' (by positivity) ht h.volV ?_
  refine hp.trans (add_le_add ?_ le_rfl)
  unfold ExcessBound at hex
  exact hex.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv (by positivity)))

theorem cost_pos (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (hz : 0 < Z)
    (hl : 0 < L) : 0 < cost c C δ Z L := by unfold cost; positivity

theorem cube (hν : Active ν) (hr : 0 < r) (hR : 0 < R)
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (hk : 1 ≤ K) (hl : 0 < L) (hz' : 0 < Z)
    (h : Patch ν r R δ K L U V Y) (hx : x ∈ remote R)
    (hs : c * (r:ℝ)^3 * (A ν R * B ν R) ≤ ∑ y ∈ Y, fourPoint ν x z y y)
    (he : A ν R * B ν r ≤ C * (A ν r * B ν R))
    (hex : ∀ u ∈ U, ExcessBound ν x z u V Y r R Z) :
    δ * cost c C δ Z L * (r:ℝ)^6 * A ν R^2 ≤
      ∑ u ∈ box (5*r/2), ∑ v ∈ box (5*r/2), fourPoint ν x z u v := by
  have hb := Finset.sum_le_sum (s := U) fun u hu =>
    row hν hr hR hc hC hd hk hl hz' h hx hs he hu (hex u hu)
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  have hcost := cost_pos hc hC hd hz' hl
  refine le_trans ?_ (hb.trans (Finset.sum_le_sum_of_subset_of_nonneg h.left
    (fun t _ _ => Finset.sum_nonneg fun y _ => nonneg hν _ _ _ _)))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h.volU (by positivity))

def reward (c C δ Z L : ℝ) : ℝ :=
  (δ * cost c C δ Z L)^2 / (2 * pointDecayConstant^2)

theorem reward_pos (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (hz : 0 < Z) (hl : 0 < L) :
    0 < reward c C δ Z L := by
  have := cost_pos hc hC hd hz hl
  have := pointDecayConstant_pos
  unfold reward
  positivity

theorem window (hν : Active ν) (hr : 0 < r) (hR : 4*r ≤ R)
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ) (hk : 1 ≤ K) (hl : 0 < L) (hz' : 0 < Z)
    (h : Patch ν r R δ K L U V Y) (hx : x ∈ remote R) (hz : z ∈ remote R)
    (hs : c * (r:ℝ)^3 * (A ν R * B ν R) ≤ ∑ y ∈ Y, fourPoint ν x z y y)
    (he : A ν R * B ν r ≤ C * (A ν r * B ν R))
    (hex : ∀ u ∈ U, ExcessBound ν x z u V Y r R Z) {w : Site → ℝ} (hw : Window r w) :
    reward c C δ Z L * A ν R^2 ≤ M ν r R w := by
  have hp : 0 < R := by omega
  have ha := hν.A_pos hp
  have hcost := cost_pos hc hC hd hz' hl
  have ht := pointDecayConstant_pos
  have hq := cube hν hr hp hc hC hd hk hl hz' h hx hs he hex
  have hsq := (pow_le_pow_left₀ (by positivity) hq 2).trans
    (reflection hν hr hR (mem_remote.mp hx).2 (mem_remote.mp hz).2 hw)

  rw [reward,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)^12 * A ν R^2 by positivity)
  convert hsq using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Average
