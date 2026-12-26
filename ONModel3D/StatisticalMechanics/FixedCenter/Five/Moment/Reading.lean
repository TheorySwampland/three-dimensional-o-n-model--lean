module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Tail

/-! Conditional readings and their numerators in share coordinates. The
imbalance uses the dimensionless share, so the radius factor is explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Split
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V}
  {J : E → ℝ} {d : V → ℝ} {D : ℝ}

def shift (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) :=
  avg d (plus u v J s d) (fun w => 2*w i - d i)

def imbalance (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) :=
  ∫ q, plus u v J s d (x d q) * (2*(q i).val - 1)

theorem continuous_imbalance (u v : E → V) (J s : E → ℝ) (i : V) :
    Continuous (fun d => imbalance u v J s d i) := by
  refine continuous_average (f := fun d q => plus u v J s d (x d q) * (2*(q i).val - 1)) ?_
  exact (continuous_plus u v J s).mul (by fun_prop)

theorem mass_avg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (hd : Box d)
    {g : (V → ℝ) → ℝ} (hg : Continuous g) :
    mass d (plus u v J s d) * avg d (plus u v J s d) g =
      ∫ q, plus u v J s d (x d q) * g (x d q) := by
  have hf := plus_weight u v hJ s d
  rw [avg, hf.integral hd hg.continuousOn, mul_div_cancel₀ _ (hf.mass_pos hd).ne']

theorem mass_shift (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (hd : Box d) (i : V) :
    mass d (plus u v J s d) * shift u v J s d i = d i * imbalance u v J s d i := by
  rw [shift, mass_avg u v hJ s hd (by fun_prop), imbalance, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun q => by simp only [x]; ring)

theorem shift_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (hd : Box d) (i : V) :
    0 ≤ shift u v J s d i := by
  have hf := plus_weight u v hJ s d
  have hc : Continuous (fun w : V → ℝ => w i) := continuous_apply i
  have ha := avg_cross hd hf (minus_weight u v hJ s d) (plus_cross u v hJ s d) hc
    (fun _ _ h => h i)
  unfold minus at ha
  rw [hf.avg_flip hd hc] at ha
  simp only [Pi.sub_apply] at ha
  rw [hf.sub (U := fun _ => d i) hd continuousOn_const hc.continuousOn, hf.const hd] at ha
  rw [shift, hf.sub (U := fun w => 2*w i) (W := fun _ => d i) hd
    (continuous_const.mul hc).continuousOn continuousOn_const, hf.const hd,
    avg_mul d _ (fun w => w i)]
  linarith only [ha]

theorem imbalance_nonneg (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (hd : Box d) (i : V) :
    0 ≤ imbalance u v J s d i := by
  refine nonneg_of_mul_nonneg_right ?_ (hd.pos i)
  rw [← mass_shift u v hJ s hd i]
  exact mul_nonneg (mass_pos hJ u v s d).le (shift_nonneg u v hJ s hd i)

variable [DecidableEq V]

def visitAvg (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) :=
  avg d (plus u v J s d) (fun w => Angular.visits u v J s w i)

def tailAvg (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (K : ℝ) :=
  avg d (plus u v J s d) (fun w => Angular.tail u v J s w i K)

def visitMass (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) :=
  ∫ q, plus u v J s d (x d q) * Angular.visits u v J s (x d q) i

def tailMass (u v : E → V) (J s : E → ℝ) (d : V → ℝ) (i : V) (K : ℝ) :=
  ∫ q, plus u v J s d (x d q) * Angular.tail u v J s (x d q) i K

variable (h : Network u v J D) (s : E → ℝ)
include h

theorem continuous_visitMass (i : V) : Continuous fun d => visitMass u v J s d i :=
  continuous_average (f := fun d q => plus u v J s d (x d q) * Angular.visits u v J s (x d q) i)
    ((continuous_plus u v J s).mul ((Angular.continuous_visits h s i).comp continuous_share))

theorem continuous_tailMass (i : V) (K : ℝ) : Continuous fun d => tailMass u v J s d i K :=
  continuous_average (f := fun d q => plus u v J s d (x d q) * Angular.tail u v J s (x d q) i K)
    ((continuous_plus u v J s).mul ((Angular.continuous_tail h s i K).comp continuous_share))

theorem mass_visit (hd : Box d) (i : V) :
    mass d (plus u v J s d) * visitAvg u v J s d i = visitMass u v J s d i :=
  mass_avg u v h.strength s hd (Angular.continuous_visits h s i)

theorem mass_tail (hd : Box d) (i : V) (K : ℝ) :
    mass d (plus u v J s d) * tailAvg u v J s d i K = tailMass u v J s d i K :=
  mass_avg u v h.strength s hd (Angular.continuous_tail h s i K)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
