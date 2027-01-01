module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Threshold.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chord cutoff can be varied uniformly on each compact family
once short multipliers are known to be small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point radius)
open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open Final.Moment (Test Shape Range Weight Minor Suitable readWeighted)
open scoped Topology

variable {t s u h K A B n ε C b R : ℝ} {x y z q : Point 2}
    {F : Frame} {w : Window}

open Final.Raw (gateAt)
open Final.Raw.Profile (span)
variable {ω g : Point 2 → ℝ} {m d α H E : ℝ}

def Estimate (F : Frame) (w : Window) (K m R E : ℝ) :=
  ∀ B ρ L c x, Range B ρ L c x m → Local K B ρ L c x →
    ∀ ω g, Shape B ρ L c ω → Test B x g →
      ∀ J, Suitable F B c J → (∀ z, J z ≠ 0 → ‖F.position z‖ ≤ R⁻¹) →
        ∀ i, |readWeighted F w ω g J i| ≤ E

theorem short_read (e : Bench K t s u x) (a : Side K A)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) (hm : log (large K) ≤ m)
    (hp : 0 < R) (he : 0 < ε) (hc : 1 ≤ C) (hs : Split C)
    (hg : Test (Gate.scale t s u x) (center t s u x) g)
    (hv : Estimate F w (large K) m R E) (i : Fin 3) :
    |readWeighted F w (lengthLog t s x u) g (restrict F R (gateAt F t s u ε x)) i| ≤
      C*(E+E) := by
  obtain ⟨hr,hl,hw⟩ := local_data e a hh hm
  obtain ⟨I,J,hI,hJ,h⟩ := hs e he F
  have hi := hv _ _ _ _ _ hr hl _ _ hw hg _ (suitable (Or.inl hI)) (supported hp _) i
  have hj := hv _ _ _ _ _ hr hl _ _ hw hg _ (suitable (Or.inr hJ)) (supported hp _) i
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add hi hj)) (zero_le_one.trans hc)))
  rw [← abs_of_nonneg (zero_le_one.trans hc),← abs_mul]
  congr 1
  simp only [readWeighted,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [restrict,h]
  ring

theorem read_difference (e : Bench K t s u x) (a : Side K A)
    (hh : h ∈ Ioc (0:ℝ) (min A (1/100))) (hm : log (large K) ≤ m)
    (hp : 0 < R) (he : Narrow K n R ε) (hb : b ∈ Ioc 0 ε)
    (hx : Lattice.outer t s n x u ≠ 0)
    (hc : 1 ≤ C) (hs : Split C)
    (hg : Test (Gate.scale t s u x) (center t s u x) g)
    (hv : Estimate F w (large K) m R E) (i : Fin 3) :
    |readWeighted F w (lengthLog t s x u) g (gateAt F t s u b x) i -
      readWeighted F w (lengthLog t s x u) g (gateAt F t s u ε x) i| ≤ 4*C*E := by
  have h₁ := short_read e a hh hm hp hb.1 hc hs hg hv i
  have h₂ := short_read e a hh hm hp (hb.1.trans_le hb.2) hc hs hg hv i
  refine le_trans (le_of_eq ?_) ((abs_sub ..).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  congr 1
  simp only [readWeighted,← Finset.sum_sub_distrib,← sub_mul,difference e hp he hb hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed.Threshold
end
