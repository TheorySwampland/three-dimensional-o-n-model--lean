module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Light
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Make room for a central reading whose support grows with the
source displacement. The same charge is required at every larger cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

def Enclosed (F : Frame) (B : ℝ) (z : Site) (R : ℝ) (f : Point 2 → ℝ)
    (X : Observable) (K : ℝ) :=
  ∀ k ≥ B, Paid (F.region 0 (B/10^9)) (F.site (F.removed k 0 (field F R z f))) X K

theorem scaled (h : Unit.Large F z f Y M B R P C) (hν : IsFreeBoundaryState betaChi F.ν)
    (hx : Enclosed F B z R f X K) (hh : H ∈ Ioc (0:ℝ) 1) (hl : Light B H f)
    (hj : F.mass f ≤ J) :
    Meter (frame F B) (R/B) z (pull F B f) X Y (B^3 / Unit.ratio F B * M) K J C P (C*H) := by
  have hb := zero_lt_one.trans_le h.unit
  have hc := zero_lt_one.trans_le h.high
  have hp := hh.1
  have ht := h.smooth.1
  have ho : ∀ s ≥ (1:ℝ), ∀ t ∈ Icc s (2*s), ∀ I,
      (frame F B).CoversField ((frame F B).band s t 0
        (field (frame F B) (R/B) z (pull F B f))) I →
      Price.mean I ((frame F B).site ((frame F B).removed s 0
        (field (frame F B) (R/B) z (pull F B f))))
        (fun σ => |(frame F B).weight ((frame F B).band s t 0
          (field (frame F B) (R/B) z (pull F B f))) σ - 1|) ≤ C*H*s^(-5/4:ℝ) := by
    intro s hs t ht I hi
    rw [Unit.outer hb] at hi ⊢
    exact light_band h.allow h.time ⟨h.smooth.1,h.smooth.2.trans (by norm_num)⟩
      (h.positive.blank F _ _) hh h.bounded h.unit
      (hl.mono (Frame.blank_le h.positive.nonneg F _ _) h.unit) hs ht hi
  refine ⟨⟨Unit.pulled hb F h.positive,(Unit.mass hb F f).le.trans hj,
    (Frame.mass_one hν ht h.positive.toCompactSource h.positive.nonneg).trans hj,h.high,
    ?_,?_,h.distant,?_,?_⟩,by positivity,ho⟩
  · intro s hs
    rw [Unit.outer hb,Unit.truncated hb,Unit.site hb,
      show (1:ℝ)/10^9 = (B/10^9)/B by field_simp,Unit.region hb]
    exact hx _ (le_mul_of_one_le_right hb.le hs)
  · intro s hs t ht I hi
    exact (ho s hs t ht I hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.le hh.2) (rpow_nonneg (zero_le_one.trans hs) _))
  · rw [Unit.index hb]; exact h.support
  rw [Unit.index hb]; exact h.price

theorem enlarge (h : Remove.Charged F f z X K R) (hb : 1 ≤ B) :
    Enclosed F B z R f X K :=
  fun k hk => (h.inner _ (hb.trans hk)).extend
    (F.region_mono _ (div_le_div_of_nonneg_right hb (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
