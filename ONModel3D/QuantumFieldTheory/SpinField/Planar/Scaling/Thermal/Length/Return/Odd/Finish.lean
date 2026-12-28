module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Finish

/-! Start at the empty stack and close the iteration by
folded positivity with uniform constants in the exterior radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter NonGaussian
open Collision.Ring (Stack Gauge)
open Harmonic.Spatial (point)
open Collision.Odd (Coefficient error SourceAt Near finalError remainder price radius_small_at
  price_one)

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {C M T η H ε R ζ h δ : ℝ} {S : Stack}
  {d k : ℕ} {J : Coefficient}

theorem ApproxAt.empty (hζ : 0 < ζ) (hh : 0 ≤ h) :
    ApproxAt ν z Γ H T M R ζ h d 0 Stack.empty ζ (fun _ _ _ _ _ => 0) where
  pos := hζ
  single := by
    intro B _
    filter_upwards with n P N L ht p hp
    simpa only [pow_zero,mul_one,error] using ht.2.2 p hp
  triple := by
    intro B u _ _ _
    filter_upwards with n P N L ht p q v hv
    simpa only [mul_zero,sub_zero,sub_self,abs_zero,error] using hh

theorem ApproxAt.finish (ha : ApproxAt ν z Γ H T M R ζ h d k S δ J)
    (hs : ReadyAt ν z Γ C M T η H ε S) (hh : 0 < h) (hu : h ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ ρ →
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, SourceAt (ν n) z Γ H R ζ h B d n P N L →
    ∀ {p q v}, Near n u p q v →
      |Collision.Odd.averageTripleAt Stack.empty (ν n) z n Γ B P N u p q v - L * J n u p q v| ≤
        finalError (remainder d T M + R) R (price d T) h k := by
  obtain ⟨ρ,hρ,hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (radius_small_at Γ hs.control.small hs.centered.pos hh)
  refine ⟨min ρ δ, lt_min hρ ha.pos, fun {B u} hB hp hδ => ?_⟩
  obtain ⟨hρ',hδ'⟩ := le_min_iff.mp hδ
  obtain ⟨hu',_,hc⟩ := hr (show u ∈ Set.Ioc 0 ρ from ⟨hp,hρ'⟩)
  filter_upwards [ha.single hB,ha.triple hB hp hδ',hs.pair_average d hB hp hu']
    with n h1 h3 h₂ P N L ht p q v hv
  have hbound (i : Site) (hi : ‖point n i‖ ≤ u/8) :
      |Collision.Odd.averageSingleAt S (ν n) z n Γ B P N i| ≤ error (remainder d T M + R) h k + R*(1-h)^k := by
    have hm := pow_nonneg (sub_nonneg.mpr hu) k
    have ht' := (abs_sub_abs_le_abs_sub _ _).trans (h1 ht i (by linarith))
    rw [abs_mul,abs_of_nonneg hm] at ht'
    linarith only [ht',mul_le_mul_of_nonneg_right ht.2.1 hm]
  have hF := (h₂ ht.1 hv).trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (hbound p hv.first) (hbound q hv.second))
      (by norm_num))
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num)
      (zero_le_one.trans (price_one d hs.nonneg)))))
  have hD := h3 ht hv
  have hdiff := abs_sub_abs_le_abs_sub
    (Collision.Odd.averageTripleAt Stack.empty (ν n) z n Γ B P N u p q v - L * J n u p q v)
    (Collision.Odd.averageTripleAt S (ν n) z n Γ B P N u p q v)
  rw [abs_sub_comm] at hD
  unfold finalError
  linarith only [hF,hdiff,hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
