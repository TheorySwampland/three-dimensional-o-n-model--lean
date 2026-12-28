module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Uniform

/-! Only dyadic peaks above a prescribed threshold require field
tests. If the quotient stays bounded the unit scale suffices, and
bounded original radii use no interface estimates at all. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge
open Ring.Patch (fixed)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : Bridge.Graph V E) (p : V → Site) (P : Site → V) (x : V) (S : Finset V)
    (β K M : ℝ) (L s : ℕ)

def OnPeak : Prop :=
  ∀ i : ℕ, L*2^i ≤ s → Peak β i → M < quotient β (2^i) → Trial g p P x S β K s (2^i)

def unitCost := ((box (3*1)).card : ℝ) * X betaChi 1

def bound (H K M : ℝ) (L : ℕ) : ℝ :=
  max (Wire.weight betaChi (L+4))
    (max (32 * scaleCost L * K * H) (32 * (scaleCost L * M) * unitCost * H))

theorem bound_pos (H K M : ℝ) (L : ℕ) : 0 < bound H K M L := by
  have hβ := Threshold.betaChi_pos
  have h := positive (β := betaChi) ⟨hβ,le_rfl⟩ (L+4)
  exact lt_of_lt_of_le (Real.sqrt_pos_of_pos (mul_pos (by positivity) h)) (le_max_left _ _)

theorem unitCost_nonneg : 0 ≤ unitCost :=
  mul_nonneg (Nat.cast_nonneg _) (positive ⟨Threshold.betaChi_pos,le_rfl⟩ 1).le

variable {g p P x S β K M L s} {D L' : ℕ} {H : ℝ}

theorem trial_one (hb : β ∈ Set.Ioc 0 betaChi) (hP : ∀ y, p y ∈ box (3*s) → P (p y) = y) :
    Trial g p P x S β unitCost s 1 := by
  refine trial_finite hP (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [level_sq hb,Nat.cast_one, one_pow,div_one]
  exact Finset.sum_le_sum fun i _ =>
    StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono hb.1.le hb.2 i

theorem OnPeak.weaken (h : OnPeak g p P x S β K M L s) (hl : L ≤ L') :
    OnPeak g p P x S β K M L' s :=
  fun i hi => h i ((Nat.mul_le_mul_right _ hl).trans hi)

theorem Local.select (h : Local g p x S s) (ha : Arm g p S β H s)
    (hh : OnPeak g p P x S β K M L s)
    (hb : β ∈ Set.Ioc 0 betaChi) (hH : 0 < H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 16 ≤ L) (hc : H^2 * slidingConstant ≤ L) (hd : 3*s ≤ D)
    (hP : ∀ y, p y ∈ box (3*s) → P (p y) = y) :
    fixed g x S * Wire.weight β s ≤
      bound H K M L * ∑ y ∈ box D, response g 1 x (P y) := by
  have hR : 0 ≤ ∑ y ∈ box D, response g 1 x (P y) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  rcases lt_or_ge s L with hs|hs
  · have hS (i : V) (hi : i ∈ S) : ∃ z ∈ box D, P z = i := by
      have hm := Cut.box_subset (show s ≤ 3*s by omega) (h.inner i hi)
      exact ⟨p i,Cut.box_subset hd hm,hP i hm⟩
    rw [mul_comm]
    exact mul_le_mul ((weight_small hb (L := L) (by omega)).trans (le_max_left _ _))
      (fixed_sum g x S _ P hS) (fixed_nonneg ..) (bound_pos _ _ _ _).le
  have hL' : 1 ≤ L := by omega
  have he := (scaleCost_pos hL').le
  obtain ⟨i,hi,hsi,hq⟩ := pick hb hL' hs
  rcases le_or_gt (quotient β (2^i)) M with hl|hl
  · have h₁ : 1 ≤ quotient β 1 := by
      rw [quotient,Nat.cast_one,div_one]
      exact one_le_susceptibility (free_regular hb).nonneg _
    have hq' : quotient β s ≤ (scaleCost L * M) * quotient β 1 :=
      (hq.trans (mul_le_mul_of_nonneg_left hl he)).trans
        (le_mul_of_one_le_right (mul_nonneg he hM) h₁)
    have h₀ : H^2 * slidingConstant * (1:ℕ) ≤ s := by
      rw [Nat.cast_one,mul_one]
      exact hc.trans (Nat.cast_le.mpr hs)
    exact (h.exchange ha (trial_one hb hP) hb hH unitCost_nonneg le_rfl
      (by omega) hd h₀ (mul_nonneg he hM) hq').trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hR)
  have h₀ := (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (2^i))).trans
    (show (L:ℝ) * (↑(2^i : ℕ):ℝ) ≤ s by exact_mod_cast hsi)
  exact (h.exchange ha (hh i hsi hi hl) hb hH hK (one_le_pow₀ one_le_two)
    ((Nat.mul_le_mul_right _ hL).trans hsi) hd h₀ he hq).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
