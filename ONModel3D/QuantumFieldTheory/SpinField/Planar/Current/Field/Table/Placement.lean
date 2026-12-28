module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Weight

/-! The ordinary cross weight is chosen at half the separation. The
radius of each auxiliary dipole is then reduced until its correlation
pays for the normalizing denominator in the exchange recursion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Decay (axis IsRecord)
open StatisticalMechanics.PhaseDiagram.Decay.Growth (radius_axis)
open Charge.Tail (radius)
open Critical (slidingConstant)
open Four (price)

variable {ν : State} {A B c L h : ℝ} {n k m : ℕ}

theorem half_separation (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (hn : 2 ≤ n) (i : ℕ)
    (hm : magnet h ≤ Real.sqrt (boxDensity ν (2^(i+n+k))))
    (z : Site) (hz : 2^(i+n)/2 ≤ radius z) :
    twoPoint (state h) z ≤ loss (k+1) * boxDensity ν (2^(i+n+k)) := by
  let j := i+n-1
  have hj : i+n = j+1 := by unfold j; omega
  have hr : i+n+k = j+(k+1) := by omega
  have he : 2^(i+n)/2 = (2:ℕ)^j := by rw [hj,pow_succ,Nat.mul_div_cancel _ (by decide)]
  rw [he] at hz
  rw [hr] at hm ⊢
  exact outer_ordinary hν hh j (k+1) hm z hz

theorem placed (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (hc : 0 < c) (hc' : c ≤ 1) (hl : ∀ j : ℕ, ∀ z : Site,
      radius z ≤ 6*2^j → c * boxDensity ν (2^j) ≤ twoPoint ν z)
    (hr : ∀ j : ℕ, IsRecord (amplitude ν) 2 A (2^j))
    (hL : 1 ≤ L) (hn : 2 ≤ n)
    (hn' : L * loss (k+1) * slidingConstant ≤ c * (2:ℝ)^(n+k))
    (i : ℕ) (hm : magnet h ≤ Real.sqrt (boxDensity ν (2^(i+n+k)))) (hB : 1 ≤ B)
    (hv : ∀ d : ℕ, d ≤ i+n+k → Real.sqrt (Charge.axial (state h) (2^d)) ≤ price ν B d)
    {F : Finset Site} {o : Site} (hf : Four.Fits F o (i+n+k)) (x : Fin m → Site)
    (hx : ∀ a, x a ∈ F) (hd : ∀ a b, a ≠ b → 2^(i+n) ≤ radius (x a - x b)) :
    let j := i+n+k
    let u := boxDensity ν (2^j)
    Layout h (2^i) (c * u) (loss (n+k) * u)
      (enlargement A c (n+k) * price ν B j) (Real.sqrt (loss (k+1) * u)) L (place x (2^i)) := by
  let j := i+n+k
  let u := boxDensity ν (2^j)
  have hu : 0 < u := boxDensity_pos hν (by positivity)
  have hs : 4*2^i ≤ (2:ℕ)^(i+n) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn)
  have hlow (z : Site) (hz : radius z ≤ 6*2^j) : c*u ≤ twoPoint (state h) z :=
    (hl _ _ hz).trans (free_le_field hν hh z)
  have ha : c * u ≤ axial ν (2^j) :=
    hl _ (axis (2^j)) (by rw [radius_axis]; omega)
  have hD := mul_pos (loss_pos (k+1)) hu
  have hprice := Four.price_pos hν (zero_lt_one.trans_le hB) j
  refine ⟨⟨mul_pos hc hu,mul_pos (loss_pos _) hu,mul_pos (enlargement_pos _ hc _) hprice,
    ?_,?_,?_⟩, Real.sqrt_pos.mpr hD,?_,distance hd hs,?_,?_,?_⟩
  · intro z hz
    have he : 2^i ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by unfold j; omega)
    exact hlow _ (by omega)
  · have hm' : magnet h ≤ Real.sqrt (boxDensity ν (2^(i+(n+k)))) := by rwa [← add_assoc]
    simpa only [← add_assoc] using outer_ordinary hν hh i (n+k) hm'
  · have hm' : magnet h ≤ Real.sqrt (boxDensity ν (2^(i+(n+k)))) := by rwa [← add_assoc]
    have ha' : c * boxDensity ν (2^(i+(n+k))) ≤ axial ν (2^(i+(n+k))) := by
      rw [← add_assoc]
      exact ha
    simpa only [← add_assoc] using
      outer_charge hν hh hc hB hr i (n+k) ha' hm' (by rwa [← add_assoc])
  · rw [Real.sq_sqrt hD.le]
    exact mul_le_mul_of_nonneg_right (hc'.trans (loss_one _)) hu.le
  · intro a b hab
    rw [Real.sq_sqrt hD.le]
    exact half_separation hν hh hn i hm _ (cross_distance hd hs (Ne.symm hab))
  · exact fun a b => hlow _ (max_distance hf hx b a)
  · intro a
    rw [Real.sq_sqrt hD.le,bond,place,place,add_sub_cancel_left]
    exact dipole_lower hν hL hl hn' i hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
