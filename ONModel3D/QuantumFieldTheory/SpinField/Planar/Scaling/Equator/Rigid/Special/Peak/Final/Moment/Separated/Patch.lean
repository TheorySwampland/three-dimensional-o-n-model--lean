module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial envelope centered at a grid site supplies the shrinking dose for each outer band. A single universal price is used on all cut reference graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}

def Thin (F : Frame) (j : Site) (A : ℝ) (f : Point 2 → ℝ) :=
  ∀ y, f y ≤ A*(1+‖y-F.position j‖)^(-(17/4:ℝ))

theorem Thin.mono (hh : Thin F j A f) (he : g ≤ f) : Thin F j A g :=
  fun y => (he y).trans (hh y)

structure Sparse (F : Frame) (j : Site) (A B C : ℝ) (f : Point 2 → ℝ) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  time : 0 ≤ F.t
  smooth : F.ρ ∈ Ioc (0:ℝ) 1
  source : PositiveSource f B
  thin : Thin F j A f
  amp : 1 ≤ A
  unit : 1 ≤ B
  allow : Band.Allow F.ν B C
  cost : 1 ≤ C

variable (h : Sparse F j A B C f)
include h

theorem Sparse.patch (hu : A ≤ u) (hv : v ∈ Icc u (2*u)) (I : Finset Site)
    (hi : F.CoversField (F.band u v j f) I) :
    Price.mean I (F.site (F.removed u j f)) (fun σ => |extra F j f u v σ|) ≤
      C*A*u^(-5/4:ℝ) := by
  have ha := zero_lt_one.trans_le h.amp
  have hb := zero_lt_one.trans_le h.unit
  have hu' := h.amp.trans hu
  have hp := ha.trans_le hu
  have hg := h.source.band F j hp hv.1
  have hd : A*u^(-5/4:ℝ) ≤ 1 := by
    have ht := rpow_le_rpow_of_exponent_le hu' (by norm_num : (-5/4:ℝ) ≤ -1)
    exact (mul_le_mul hu ht (by positivity) hp.le).trans_eq
      (by rw [rpow_neg_one,mul_inv_cancel₀ hp.ne'])
  rw [mul_assoc]
  refine h.allow rfl h.time h.smooth (h.source.removed F u j) hg.toCompactSource hg.nonneg u hu' _
    ⟨by positivity,hd⟩ ?_ j (fun y hy => (Band.placement hp hv _ _ _ y hy).2) I hi
  intro y
  by_cases hy : F.band u v j f y = 0
  · rw [hy,mul_zero]; positivity
  have he := (Band.placement hp hv F f j y hy).1
  rw [dist_eq_norm] at he
  have hl := rpow_le_rpow_of_nonpos hp (he.trans (le_add_of_nonneg_left zero_le_one))
    (by norm_num : -(17/4:ℝ) ≤ 0)
  refine (mul_le_mul_of_nonneg_left ((Band.upper h.source F j u v y).trans
    ((h.thin y).trans (mul_le_mul_of_nonneg_left hl ha.le))) (pow_nonneg hp.le 3)).trans ?_
  rw [mul_left_comm (u^3),← rpow_natCast,← rpow_add hp]
  norm_num
  exact le_mul_of_one_le_left (by positivity) h.unit

theorem Sparse.mass (hk : A ≤ k) :
    |F.mass f - F.mass (F.removed k j f)| ≤ Center.total * (C*A*F.mass f*k^(-5/4:ℝ)) := by
  have hx : IsBoundedObservable (1:Observable) := .of_continuous continuous_const
  have ha := zero_lt_one.trans_le h.amp
  have hc := zero_lt_one.trans_le h.cost
  have he := tail (j := j) h.free h.smooth.1 h.source le_rfl hx (h.amp.trans hk)
    (show 0 ≤ C*A by positivity)
  have hh (g : Point 2 → ℝ) : Source.Expansion.raw F g 1 = F.mass g := by
    simp only [Source.Expansion.raw,Pi.one_apply,one_mul,Frame.mass]
  rw [hh,hh] at he
  refine he (fun u hu v hv => ?_)
  rw [one_mul]
  have hp := ha.trans_le (hk.trans hu)
  have hg := h.source.band F j hp hv.1
  obtain ⟨I,hi⟩ := F.covers_compact hg.compact
  refine ⟨I,Paid.direct ((Frame.covered_weight h.smooth.1 hg.toCompactSource).sub
    (.of_continuous continuous_const)) ?_ (fun D hd => h.patch (hk.trans hu) hv D (hi.mono hd))⟩
  exact fun _ _ e => congrArg (fun x => x-1) (hi.weight_support h.smooth.1 hg.integrable e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
