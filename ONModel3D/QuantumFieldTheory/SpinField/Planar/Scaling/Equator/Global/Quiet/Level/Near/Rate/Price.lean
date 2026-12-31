module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Rate.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponents for the confined perturbations. The nominal band
width is m to the power −9999/10000. Constants are uniform over
all directions in the fixed latitude interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate

open Filter Real Set
open Level.Near.Strip (massOrder normOrder)
open scoped Topology

def narrow : ℝ := -(9999/10000)
def probe : ℝ := 1/100
def moment : ℝ := 48/100
def tolerance : ℝ := -(1/100)
def slack : ℝ := 1/2000

variable {ι : Type*} {l : Filter ι} {m T s p A : ι → ℝ} {Δ a b k : ℝ}

theorem Order.odd (hT : Order l m (3-Δ) T) (hs : Order l m narrow s) :
    Order l m (2-Δ+1/10000) (fun i => Rim.odd Δ (T i) (s i)) := by
  refine ((hT.left 2).mul (hs.left (2*Rim.slope (3-Δ)))).raise ?_
  unfold narrow
  linarith only

theorem Order.even (hT : Order l m (3-Δ) T) (hs : Order l m narrow s) :
    Order l m (1-Δ+2/10000) (fun i => Rim.even Δ (T i) (s i)) := by
  refine ((hT.left 2).mul ((hs.pow 2).left (8*Rim.curve (3-Δ)))).raise ?_
  unfold narrow
  norm_num
  linarith only

theorem Order.size (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : Order l m a A) (hs : Order l m b s) (h : ∀ᶠ i in l, 0 ≤ s i) :
    Order l m (a + b*normOrder Δ) (fun i => Flux.size Δ (A i) (s i)) :=
  (hA.mul (hs.rpow (by unfold normOrder; linarith only [hΔ.2]) h)).right _

theorem Order.width (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : Order l m a A) (hs : Order l m b s) (h : ∀ᶠ i in l, 0 ≤ s i)
    (hp : Order l m Δ p)
    (h₁ : a + b*massOrder + Δ ≤ k) (h₂ : a+b*normOrder Δ ≤ k) (h₃ : b*3 ≤ k) :
    Order l m k (fun i => Flux.width Δ (A i) (s i) (p i)) := by
  have hi := (((hA.mul (hs.rpow (by norm_num [massOrder]) h)).right Strip.massCost).mul hp).raise h₁
  have hj := (Order.size hΔ hA hs h).raise h₂
  exact ((hi.add hj).add ((hs.pow 3).raise (by exact_mod_cast h₃))).right _

theorem Order.budget (hm : Tendsto m l atTop) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : Order l m (2-Δ+1/10000) A) (hs : Order l m narrow s)
    (h : ∀ᶠ i in l, 0 ≤ s i) (hp : Order l m Δ p) :
    Order l m slack (fun i => Flux.budget Δ (A i) (s i) (p i)) := by
  have hh : Order l m slack (fun i => Flux.width Δ (A i) (s i) (p i)) :=
    Order.width hΔ hA hs h hp
      (by norm_num [massOrder,narrow,slack]; linarith only)
      (by unfold narrow slack normOrder; linarith only [hΔ.1])
      (by norm_num [narrow,slack])
  exact ((const hm 1).raise (by norm_num [slack])).add (((hh.left 2).left 2).left π)

theorem Order.trace (hm : Tendsto m l atTop) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hT : Order l m (3-Δ) T) (hp : Order l m Δ p) :
    Order l m 3 (fun i => T i * Flux.width Δ 1 1 (p i)) := by
  have hh : Order l m Δ (fun i => Flux.width Δ 1 1 (p i)) :=
    Order.width hΔ (const hm 1) (const hm 1) (.of_forall fun _ => zero_le_one) hp
      (by linarith only) (by linarith only [hΔ.1]) (by linarith only [hΔ.1])
  exact (hT.mul hh).raise (by linarith only)

theorem Order.halo (hm : Tendsto m l atTop) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hs : Order l m narrow s) (h : ∀ᶠ i in l, 0 ≤ s i) (hp : Order l m Δ p) :
    Order l m (Δ-2+4/10000)
      (fun i => Flux.unit * (2*(π*Flux.width Δ 1 (2*s i) (p i)))) := by
  have hh : Order l m (Δ-2+4/10000) (fun i => Flux.width Δ 1 (2*s i) (p i)) :=
    Order.width hΔ (const hm 1) (hs.left 2) (h.mono fun _ hi => mul_nonneg zero_le_two hi) hp
      (by unfold narrow massOrder; linarith only)
      (by unfold narrow normOrder; linarith only [hΔ.1])
      (by unfold narrow; linarith only [hΔ.1])
  exact ((hh.left π).left 2).left _

theorem Order.tilt (hm : Tendsto m l atTop) (hA : Order l m slack A) :
    Order l m (-(1/1000)) (fun i => Tilt.error (A i) (m i ^ tolerance)) := by
  have hh := ((const hm 1).raise (show (0:ℝ) ≤ slack*(4:ℕ) by norm_num [slack])).add
    (((hA.pow 4).left Tilt.allowance).left 18)
  exact (((hh.pow 2).left 5000000000).mul (radius hm tolerance)).raise
    (by norm_num [slack,tolerance])

theorem Order.affordable (hm : Tendsto m l atTop) (hΔ : Δ ∈ Ioo (1/2:ℝ) (3/4))
    (hA : Order l m (2-Δ+2/10000) A) (hs : Order l m narrow s)
    (h : ∀ᶠ i in l, 0 ≤ s i) (hpos : ∀ᶠ i in l, 0 < A i)
    (hT : ∀ᶠ i in l, a * m i ^ (3-Δ) ≤ T i) (ha : 0 < a) :
    ∀ᶠ i in l, Flux.affordable Δ (T i) (A i) (s i) (m i ^ moment) ∧
      2^2*(2*(Flux.size Δ (A i) (s i)*π)^2) < (m i ^ tolerance)^30/12 := by
  have hl := ((radius hm moment).left 8).mul hA
  have hf := hl.below hm (show moment+(2-Δ+2/10000) < 3-Δ by unfold moment; linarith only) ha
  have hn := (Order.size hΔ hA hs h).raise
    (show (2-Δ+2/10000)+narrow*normOrder Δ ≤ -(49/100) by
      unfold narrow normOrder
      linarith only [hΔ.1])
  have hk := ((hn.right π).pow 2).left 2
  have hx := ((((radius hm moment).left 8).pow 2).mul hk).small hm (by norm_num [moment])
  have hy := (hk.left (2^2)).below hm
    (show -(49/100:ℝ)*(2:ℕ) < tolerance*(30:ℕ) by norm_num [tolerance])
    (show (0:ℝ) < 1/12 by norm_num)
  filter_upwards [hf,hpos,hT,hx.eventually_lt_const one_pos,hy,hm.eventually_gt_atTop 0]
    with i h₁ h₂ h₃ h₄ h₅ h₆
  rw [rpow_mul_natCast h₆.le,one_div,inv_mul_eq_div] at h₅
  exact ⟨⟨h₂,h₁.le.trans h₃,h₄⟩,h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rate
end
