module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential

/-! Arbitrarily small average cost on late intervals detects a
conformal cluster. In the reverse direction any fixed length works,
and the entire integral can be made arbitrarily small. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction MeasureTheory
open Selection Selection.Observation.Estimate
open Discrete (Raw signal vector signal_nonneg)
open Peak.Wall (Table Template)
open Speed (spacing exponential exponential_nonneg exponential_le continuous_exponential)
open Mesh
open scoped Topology

variable {ν : Grid.Law} {α κ ξ t₀ K ρ : ℝ} {V : ℝ → Raw} {T : Template (signal V)}
  (hν : IsFreeBoundaryState betaChi ν) (h : Table V T α κ ξ t₀ K)
  (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
  (hρ : 0 < ρ)

include hν h hj hρ

theorem quiet_window (hz : liminf (raw ν V j) atTop = 0)
    (D : ℝ) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ s in atTop, (∫ t in Set.Ioc s (s+D), exponential (signal V) t₀ ρ t ^ 2) < ε := by
  have hn : ∀ s ≥ t₀, 0 ≤ signal V s := fun _ _ => signal_nonneg ..
  obtain ⟨x,hx,hz'⟩ := (lower_visit (b := exponential (signal V) t₀ ρ)
    (.of_forall (exponential_nonneg hρ.le hn h.cap)) (.of_forall (exponential_le hρ.le hn h.cap))).mp
    ((lower_speed_iff hν h j hj hρ).mp hz)
  have hh := ((hz'.const_mul (Real.exp (ρ*D))).pow 2).const_mul D
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  refine hx.frequently (Eventually.frequently ?_)
  filter_upwards [hh.eventually_lt_const hε] with i hi
  let B := (Real.exp (ρ*D) * exponential (signal V) t₀ ρ (x i)) ^ 2
  have hc : (∫ _t in Set.Ioc (x i) (x i+D), B) = D * B := by
    rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left hD.le,smul_eq_mul]
  refine lt_of_le_of_lt ?_ (hc.trans_lt hi)
  refine setIntegral_mono_on
    (((continuous_exponential hρ.le hn h.cap).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc ?_
  intro t ht
  exact pow_le_pow_left₀ (exponential_nonneg hρ.le hn h.cap t)
    (Speed.exponential_compare (s := x i) (ℓ := D) hρ.le hn h.cap (Set.Ioc_subset_Icc_self ht)).2 2

theorem energy_iff :
    liminf (raw ν V j) atTop = 0 ↔
      ∀ (a ε : ℝ), 0 < ε → ∃ L R : ℝ, a ≤ L ∧ L < R ∧
        (∫ t in Set.Ioc L R, exponential (signal V) t₀ ρ t ^ 2) < (R-L)*ε := by
  constructor
  · intro hz a ε hε
    obtain ⟨s,hs,ha⟩ := ((quiet_window hν h j hj hρ hz 1 one_pos hε).and_eventually
      (eventually_ge_atTop a)).exists
    refine ⟨s,s+1,ha,lt_add_one s,?_⟩
    rwa [add_sub_cancel_left,one_mul]
  intro he
  have hn : ∀ s ≥ t₀, 0 ≤ signal V s := fun _ _ => signal_nonneg ..
  refine (lower_speed_iff hν h j hj hρ).mpr ((lower_iff
    (.of_forall (exponential_nonneg hρ.le hn h.cap))
    (.of_forall (exponential_le hρ.le hn h.cap))).mpr ?_)
  intro ε hε
  by_contra hh
  obtain ⟨a,ha⟩ := eventually_atTop.mp (not_frequently.mp hh)
  obtain ⟨L,R,hL,hR,hl⟩ := he a (ε^2) (pow_pos hε _)
  have hc : (∫ _t in Set.Ioc L R, ε^2) = (R-L)*ε^2 := by
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hR.le),smul_eq_mul]
  refine hl.not_ge (hc.symm.trans_le ?_)
  refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    (((continuous_exponential hρ.le hn h.cap).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    measurableSet_Ioc ?_
  exact fun t ht => pow_le_pow_left₀ hε.le (not_lt.mp (ha t (hL.trans ht.1.le))) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
