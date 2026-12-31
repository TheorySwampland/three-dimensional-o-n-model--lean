module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Quarter
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Region
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support

/-! Before propagating across a large annulus, bound the complete magnetic
product on a cube of twice the separation. The two constituent walls
have radius one quarter of that separation and do not meet. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction Determinant PhaseDiagram Projection QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed.Construction.Displacement (differences origin_mem add_mem)
open Heated.Rigid.Truncate (high high_nonneg)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Synchronous (Reading)
open Line (moveBy)
open scoped ENNReal

variable {β C ρ : ℝ} {r p m : ℕ} {v : Site} {a : Fin 2} {V : Reading}
local notation "ν" => XY.freeState β

private theorem spin_high (hμ : Detect.Row β ν) (ha : AxialPower β) (hp : 0 < p) :
    ∃ Z > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ a : Fin 2,
      high β p (Step.spin (unit ν r) a) (r/4) ≤ Z := by
  obtain ⟨Z,hZ,h⟩ := Moment.Leg.at_div hμ ha 4 (by decide) p 0 hp
  refine ⟨Z,hZ,?_⟩
  filter_upwards [h] with r hr a
  have hv := hr a [] le_rfl
  rw [differences,List.length_nil,pow_zero,div_one,mul_comm] at hv
  have he : Step.spin (unit ν r) a = (unit ν r)⁻¹ • Step.spin 1 a := by
    ext σ
    simp [Step.spin,inv_mul_eq_div]
  rw [he,Haar.high_smul β hp,abs_inv,abs_of_pos (Moment.Leg.positive hμ r),
    inv_mul_le_iff₀ (Moment.Leg.positive hμ r)]
  simpa only [Step.spin,ContinuousMap.coe_mk,div_one] using hv

private theorem product_high (hc : Moment.Control β m C) (hm : m ≤ r/4) (hp : 0 < p)
    (hr : 8 ≤ r) (hv : ‖v‖ = (r:ℝ)) (hV : DependsOn V (box (r/8) : Set Site)) (a : Fin 2) :
    high β p (V * leg ν r v a : Reading) (2*r) ≤
      C * high β (2*p) V (r/4) * (C * high β (2*p) (Step.spin (unit ν r) a) (r/4)) := by
  have h₁ : box (r/4-1) ⊆ box (2*r-1) := box_subset (by omega)
  have h₂ : move v (box (r/4-1)) ⊆ box (2*r-1) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact box_subset (by omega : r+(r/4-1) ≤ 2*r-1) (add_mem (mem_box_norm.mpr hv.le) hy)
  have h₃ : DependsOn (leg ν r v a) (move v (box (r/4-1)) : Set Site) :=
    Transfer.leg_depends ν r a (Finset.mem_map.mpr ⟨0,origin_mem _,add_zero v⟩)
  have h₄ := Transfer.predict_product β h₁ h₂ (Transfer.disjoint_quarter hr hv)
    (Transfer.support_quarter hr hV) h₃
  have h₅ := hc.predict_cube hm (by omega : 1 ≤ 2*p)
    (hV.mono (Finset.coe_subset.mpr (box_subset (by omega)))) (by omega : r/4 ≤ 2*r) (origin_mem _)
  rw [Line.moveBy_zero] at h₅
  have h₆ := hc.predict_cube hm (by omega : 1 ≤ 2*p)
    ((Step.spin_zero (unit ν r) a).mono (Finset.coe_subset.mpr (box_subset (Nat.zero_le _))))
    (by omega : r/4 ≤ 2*r) (box_subset (by omega : r ≤ 2*r-r/4) (mem_box_norm.mpr hv.le))
  rw [Moment.move_predict,Transfer.spin_leg] at h₆
  rw [Reverse.high_eq _ _ _ hp,h₄,← Reverse.high_eq _ _ _ hp]
  refine ((Haar.high_le β hp (by omega) _).trans (moment_mul ..)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₅ h₆
  exact mul_le_mul h₅ h₆ ENNReal.toReal_nonneg (mul_nonneg (zero_le_one.trans hc.cost)
    (high_nonneg ..))

private theorem arm_high (V : Reading) (c Z : ℝ) (d : Fin 3) (o : Bool) (a : Fin 2)
    (hp : 0 < p)
    (h : ∀ v : Site, ‖v‖ = (r:ℝ) →
      high β p ((V - c • (1 : Reading)) * leg ν r v a : Reading) (2*r) ≤ Z) :
    high β p (arm ν V d r o c a) (2*r) ≤ Z := by
  have hu : ‖(Pi.single d (r:ℤ) : Site)‖ = (r:ℝ) := by simp [Pi.norm_single]
  have hv := h _ hu
  cases o
  · exact hv
  have hw := h _ ((norm_neg _).trans hu)
  rw [arm,ite_eq_left rfl,mul_smul_comm,mul_sub,Haar.high_smul β hp]
  refine (mul_le_mul_of_nonneg_left ((high_sub β hp _ _ _).trans (add_le_add hv hw))
    (abs_nonneg _)).trans_eq ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

variable {s n k : ℕ → ℕ} {X : ℕ → Reading} {A : ℕ → ℝ}

theorem inner_high (hμ : Detect.Row β ν) (ha : AxialPower β) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32)
    (hs : Tendsto s atTop atTop) (hn : Tendsto n atTop atTop)
    (hx : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site))
    (hi : Initial β s X) (hh : Orbit.Inside (dyadic ν s X) n ((2:ℝ)^ρ) k A)
    (c : ℝ) (d : Fin 3) (o : Bool) (a : Fin 2) (hp : 0 < p) :
    ∃ K : ℝ, ∀ᶠ q : ℕ × ℕ in atTop.curry atTop,
      high β p (innerArm ν s n X k d o c a q) (2*spacing s n k q) ≤ K := by
  obtain ⟨m,C,hC,hc⟩ := Moment.compare
  obtain ⟨M,hM⟩ := quarter_high hμ hρ hρ' hs hn hx hi hh c (by omega : 0 < 2*p)
  obtain ⟨Z,hZ,hZ'⟩ := spin_high hμ ha (by omega : 0 < 2*p)
  have ht := spacing_top hs n k
  refine ⟨C*M*(C*Z),?_⟩
  filter_upwards [hM,quarter_support (β := β) k hn hx c,ht.eventually hZ',
    ht.eventually_ge_atTop (4*m+8)] with q hq hq' hz hr
  refine arm_high _ c _ d o a hp fun v hv => ?_
  exact (product_high (hc hμ) (by omega) hp (by omega) hv hq' a).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hq hC.le) (mul_le_mul_of_nonneg_left (hz a) hC.le)
      (mul_nonneg hC.le (high_nonneg ..)) (mul_nonneg hC.le ((high_nonneg ..).trans hq)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
