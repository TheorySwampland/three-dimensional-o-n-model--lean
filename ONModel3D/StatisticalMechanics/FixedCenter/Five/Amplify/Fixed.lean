module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Reflect
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Average

/-! Comparing a price raised on a fixed set of vertices to an unmodified
table with amplified shift. The two reflected tables differ only on that
set, so the stability and density costs are both linear in its size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset MeasureTheory
open Moderate.Exchange (tableLog tableGain tableRatio one_le_tableRatio)
open Moderate.Coupling (tableSum_pos)
open Split (Box base plus mass law base_weight plus_weight)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D p C : ℝ} {d w x y : V → ℝ} {B : Finset V}

def charge (D p C : ℝ) : ℝ := D ^ 2 + p * (D ^ 2 / 2) + C

omit [DecidableEq V] in
theorem log_base (u v : E → V) (J : E → ℝ) (d w : V → ℝ) :
    Real.log (base u v J d w) = tableLog u v J w + tableLog u v J (d-w) :=
  Real.log_mul (tableSum_pos _).ne' (tableSum_pos _).ne'

theorem log_base_le (h : Network u v J D) (hd : Box d) (hw : w ∈ Set.Icc 0 d)
    (hx : x ∈ Set.Icc 0 d) (he : ∀ i ∉ B, w i = x i) :
    Real.log (base u v J d w) ≤ Real.log (base u v J d x) + D ^ 2 * B.card := by
  have hl := tableLog_change_le h hd hx hw he
  have hr := tableLog_change_le h hd (x := d-x) (y := d-w) (B := B)
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩ ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩
    (fun i hi => by rw [Pi.sub_apply, Pi.sub_apply, he i hi])
  rw [log_base, log_base]
  linarith only [hl, hr]

theorem fixed_point (h : Network u v J D) (hd : Box d) (hp : 1 < p) (hC : 0 ≤ C)
    (hst : Stable u v J p (1/2) C) (s : E → ℝ) (B : Finset V) (hw : w ∈ Set.Icc 0 d)
    (hx : x ∈ Set.Icc 0 d) (he : ∀ i ∉ B, w i = x i)
    (hr : ∀ i, 1 / 2 * raised B d w i ≤ x i) :
    base u v J d w * Real.exp (p * A u v J s d B w) ≤
      Real.exp (charge D p C * B.card) * plus u v J (fun e => p * s e) d x := by
  have hy := raised_mem B hw
  have hu := hst (raised B d w) x (fun i => ⟨hy.1 i, (hy.2.trans hd.small) i⟩)
    (fun i => ⟨hx.1 i, (hx.2.trans hd.small) i⟩) hr s
  have hm := change_sum_le hd hy hx (B := B) (fun i hi => by
    rw [raised_of_notMem hi, he i hi])
  have hb := log_base_le h hd hw hx he
  have hg := A_le_gain h hd s B hw
  have hw0 := (base_weight u v J d).pos w hw
  have hx0 := (base_weight u v J d).pos x hx
  have ht := zero_lt_one.trans_le
    (one_le_tableRatio (u := u) (v := v) h.strength (fun e => p * s e) x)
  rw [plus, ← Real.log_le_log_iff (mul_pos hw0 (Real.exp_pos _))
    (mul_pos (Real.exp_pos _) (mul_pos hx0 ht)), Real.log_mul hw0.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (mul_pos hx0 ht).ne',
    Real.log_exp, Real.log_mul hx0.ne' ht.ne', charge]
  unfold tableGain at hu
  unfold tableGain at hg
  linarith only [hu, hb, mul_le_mul_of_nonneg_left hm hC,
    mul_le_mul_of_nonneg_left hg (zero_lt_one.trans hp).le]

theorem fixed_mass (h : Network u v J D) (hd : Box d) (hp : 1 < p) (hC : 0 ≤ C)
    (hst : Stable u v J p (1/2) C) (s : E → ℝ) (B : Finset V) :
    mass d (fun w => base u v J d w * Real.exp (p * A u v J s d B w)) ≤
      2 ^ B.card * (Real.exp (charge D p C * B.card) *
        mass d (plus u v J (fun e => p * s e) d)) := by
  have hc := (base_weight u v J d).cont.mul ((continuous_A h s d B).const_mul p).rexp
  refine mass_compare hd hc (plus_weight u v h.strength _ d) (Real.exp_pos _).le B ?_
  intro w hw
  obtain ⟨S, hs, hr⟩ := exists_reflection B hw
  refine ⟨S, hs, fixed_point h hd hp hC hst s B hw (reflect_mem S hw) (fun i hi => ?_) hr⟩
  rw [reflect_apply, ite_eq_right (show i ∉ S from fun h => hi (mem_powerset.mp hs h))]

theorem fixed_power (h : Network u v J D) (hd : Box d) (hp : 1 < p) (hC : 0 ≤ C)
    (hst : Stable u v J p (1/2) C) (s : E → ℝ) (B : Finset V) :
    (∫ w, Real.exp (p * A u v J s d B w) ∂law d (base u v J d)) ≤
      Real.exp ((charge D p C + Real.log 2) * B.card +
        Real.log (mass d (plus u v J (fun e => p * s e) d) / mass d (base u v J d))) := by
  have hb := (base_weight u v J d).mass_pos hd
  have ht := (plus_weight u v h.strength (fun e => p * s e) d).mass_pos hd
  rw [(base_weight u v J d).integral hd (((continuous_A h s d B).const_mul p).rexp.continuousOn),
    Real.exp_add, Real.exp_log (div_pos ht hb), add_mul, Real.exp_add,
    mul_comm (Real.log 2), Real.exp_natCast_mul, Real.exp_log zero_lt_two]
  refine (div_le_div_of_nonneg_right (fixed_mass h hd hp hC hst s B) hb.le).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
