module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price

/-! Folded positivity makes the odd reading small at the end of a
negative stack. Undoing the transfer leaves a coefficient independent
of the exterior, with the same error for every admissible target. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian
open Collision.Ring (Stack Gauge homogeneous)
open Harmonic.Spatial (point)

variable {ν : State} {z : UnitFn} {Γ : Gauge} {Δ C M T η H ε R ζ h δ : ℝ} {S : Stack}
  {d k : ℕ} {J : Coefficient}

theorem remainder_nonneg (d : ℕ) (hT : 0 ≤ T) (M : ℝ) : 0 ≤ remainder d T M :=
  mul_nonneg (zero_le_one.trans (price_one d hT)) (by positivity)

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
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N L}, SourceAt ν z Γ H R ζ h B d n P N L →
    ∀ {p q v}, Near n u p q v →
      |Odd.averageTripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v| ≤
        finalError (remainder d T M + R) R (price d T) h k := by
  obtain ⟨ρ,hρ,hr⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (radius_small_at Γ hs.control.small hs.centered.pos hh)
  refine ⟨min ρ δ, lt_min hρ ha.pos, fun {B u} hB hp hδ => ?_⟩
  obtain ⟨hρ',hδ'⟩ := le_min_iff.mp hδ
  obtain ⟨hu',_,hc⟩ := hr (show u ∈ Set.Ioc 0 ρ from ⟨hp,hρ'⟩)
  filter_upwards [ha.single hB,ha.triple hB hp hδ',hs.pair_average d hB hp hu']
    with n h1 h3 h₂ P N L ht p q v hv
  have hbound (i : Site) (hi : ‖point n i‖ ≤ u/8) :
      |Odd.averageSingleAt S ν z n Γ B P N i| ≤ error (remainder d T M + R) h k + R*(1-h)^k := by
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
    (Odd.averageTripleAt Stack.empty ν z n Γ B P N u p q v - L * J n u p q v)
    (Odd.averageTripleAt S ν z n Γ B P N u p q v)
  rw [abs_sub_comm] at hD
  unfold finalError
  linarith only [hF,hdiff,hD]

theorem Approx.empty (hζ : 0 < ζ) (hh : 0 ≤ h) :
    Approx ν z Δ H T M R ζ h d 0 Stack.empty ζ (fun _ _ _ _ _ => 0) :=
  (ApproxAt.empty (Γ := homogeneous Δ) hζ hh).original

theorem Approx.finish (ha : Approx ν z Δ H T M R ζ h d k S δ J)
    (hs : Ready ν z Δ C M T η H ε S) (hh : 0 < h) (hu : h ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {B u : ℝ}, H ≤ B → 0 < u → u ≤ ρ →
    ∀ᶠ n : ℕ in atTop, ∀ {P N L}, Source ν z Δ H R ζ h B d n P N L →
    ∀ {p q v}, Near n u p q v →
      |Odd.averageTriple Stack.empty ν z n Δ B P N u p q v - L * J n u p q v| ≤
        finalError (remainder d T M + R) R (price d T) h k :=
  ha.general.finish hs.general hh hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
