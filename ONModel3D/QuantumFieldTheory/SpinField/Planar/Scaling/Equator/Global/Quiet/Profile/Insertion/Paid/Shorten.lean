module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Shorten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Project the difference of two corrected insertions into one
region in the full field. This keeps the exact contact cancellation
when the other insertion also uses a projected representative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Price (Paid)

variable {F : Frame} {T : Rate F.ν} {B C a r u v x d K E : ℝ}
    {P : Pricing F.ν B} {z : Site} {f : Point 2 → ℝ}

theorem insert_mask (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) :
    F.insert u z f ω = F.mask u z f (shift z F.A) -
      (F.correction u z ω * f (F.position z)) • F.point (F.position z) := by
  rw [Rigid.Special.Source.Insertion.insert_eq,bulk_weight]
  rfl

theorem Transition.mask_cancel (p : F.Transition T u v C a r x) (hd : F.Ready P u)
    (hf : PositiveSource f B) (z : Site) (m : ℝ) (ω : Point 2 → ℝ) :
    F.insert u z f ω - F.insert v z f ω =
      (F.mask u z f (shift z F.A) - F.mask v z f (shift z F.A) -
        F.mask m z f (shift z F.A * F.field (F.band u v z f))) +
        F.mask m z f (shift z (F.packet u v z f)) -
        (f (F.position z) * (F.count u - F.count v)) •
          (F.point (F.position z) - F.mask m z f (shift z F.bare)) := by
  rw [insert_mask,insert_mask,packet_shift hd.smooth hd.positive p.adjacent
    p.prepared.room hd.resolution hf,mask_sub,mask_smul,← F.correction_sub u v z ω]
  funext σ
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem Transition.paid_shorten (p : F.Transition T u v C a r x)
    (hd : F.Ready P u) (hd' : T.margin*u ≤ d) (hs : 8*d ≤ 1)
    (h : Edge K) (hK : 0 < K) (hf : PositiveSource f B)
    (he : F.Oscillation z u f E) (ω : Point 2 → ℝ) :
    Paid (F.region z d) (F.site f) (F.insert u z f ω - F.insert v z f ω)
      (F.shortCost P T C a r u x d K E) := by
  let m := T.margin*u
  have hvm : v ≤ m := p.adjacent.2.trans (T.margin_mul hd.positive.le)
  have hm : 8*m ≤ 1 := (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 8)).trans hs
  have hready := hd.extend (p.adjacent.1.trans hvm) hm
  have h₁ := hd.paid_linear p.adjacent.1 hvm hm p.prepared.scalar.bounded
    p.prepared.inner_scalar hf z
  have h₂ := p.paid_packet hd hd' hs h hK hf he
  have h₃ := hready.paid_bare hf z
  have hb : |f (F.position z) * (F.count u - F.count v)| ≤
      B * (T.trace C * a * u^(-r) + T.noise C * exp (-x)) := by
    rw [abs_mul,abs_of_nonneg (hf.range _).1]
    exact mul_le_mul (hf.range _).2 p.difference (abs_nonneg _)
      ((hf.range 0).1.trans (hf.range 0).2)
  have hi := F.region_mono z hd'
  rw [p.mask_cancel hd hf z m ω]
  exact ((h₁.extend hi).add h₂).sub (((h₃.smul _).mono
    (mul_le_mul_of_nonneg_right hb h₃.nonneg)).extend hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
