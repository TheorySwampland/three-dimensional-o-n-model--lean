module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Mark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Aperture stability of the full physical response. Both terms
are estimated in the original units, with the same scalar size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T : ℝ}

theorem endpoint_loss (h : Base F Y w M a q p C l K R)
    (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hl : Length F w ω M p R) (hv : v ∈ Icc w.v w.u)
    (hd : Bound F w a R ω) (hg : Test B x g) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    let f := F.source (cut w.f) ω
    |endpoint F (widen w v) a f ω g J i - endpoint F w a f ω g J i| ≤
      2*R^113*v^(Y.σ/2) := by
  intro f
  have hw := zero_lt_one.trans_le (h.packet.test.trans h.packet.edge)
  have he := mark_bound hw hd hg hj
  rw [Inward.pair_split,Inward.pair_split,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add
    (mode_loss h s d hl hv (he true) i (true,false))
    (mode_loss h s d hl hv (he false) i (false,true))).trans_eq (by ring))

theorem combined (hT : 1 ≤ T) (hR : 1 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) (hs : 0 < H) :
    2*T*R^106*v^(H/4)+2*R^113*v^(H/2) ≤ 4*T*R^113*v^(H/4) := by
  have hp := zero_lt_one.trans_le hT
  have hr := zero_lt_one.trans_le hR
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hR (by decide : 106 ≤ 113)) (show 0 ≤ 2*T by positivity))
    (rpow_nonneg hv.1.le (H/4))
  have h₂ := mul_le_mul
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le_two hT)
      (pow_nonneg hr.le 113))
    (rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by linarith only [hs] : H/4 ≤ H/2))
    (rpow_nonneg hv.1.le _) (by positivity)
  linarith only [h₁,h₂]

theorem original (h : Base F Y w M a q p C l K R)
    (hD : Offset.Delta Y T) (hT : 1 ≤ T) (hv : v ∈ Icc w.v w.u) (h₂ : v^2 ≤ l)
    (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hl : Length F w ω M p R) (hd : Bound F w a R ω)
    (hb : 1 ≤ B) (hg : Test B x g) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    |readWeighted F (widen w v) ω g J i - readWeighted F w ω g J i| ≤
      4*T*R^113*v^(Y.σ/4)*a^2 := by
  have hf := zero_lt_one.trans_le h.packet.test
  have ha := h.packet.slice.size
  have hc : Continuous ω := by simpa only [Chart.lengths] using s.continuous d
  have hp := unpack h.constants.free h.smooth_pos h.bound (cut_smooth w.f).continuous
    (cut_compact hf) hc (test_continuous hg hb) J i a (w := w)
  have hp' := unpack h.constants.free h.smooth_pos h.bound (cut_smooth w.f).continuous
    (cut_compact hf) hc (test_continuous hg hb) J i a (w := widen w v)
  have hw := driven h.constants s d h.packet.test hb hg (le_trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.packet.edge (by norm_num))) h.radius) h.amount
  have hi := affine_loss h s d hl hw hD hv h₂ hj i
  have ht := endpoint_loss h s d hl hv hd hg hj i
  have hv' : v ∈ Ioc (0:ℝ) 1 := ⟨(Guard.limits h.packet).2.2.1.trans_le hv.1,
    hv.2.trans (Guard.limits h.packet).2.1.2⟩
  rw [← div_le_iff₀ (sq_pos_of_pos ha),← abs_of_pos (sq_pos_of_pos ha),
    ← abs_div,sub_div,hp',hp,sub_sub_sub_comm]
  exact (abs_sub ..).trans ((add_le_add hi ht).trans
    (combined hT h.large hv' Y.holder.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
