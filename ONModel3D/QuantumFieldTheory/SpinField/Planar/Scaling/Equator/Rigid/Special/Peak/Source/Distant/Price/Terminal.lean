module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Guard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the terminal mask directly on the prediction guard. In the
normalized variables the scalar price has the volume power at
its actual aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

open Equator.Quiet.Profile.Price (Paid)
open Source.Expansion (counter counter_nonneg counter_le)
open Source.Tail.Remove (Charged)
open Moment.Endpoint (sensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
variable {S : Shell F.ν A G} {q p D l b r d H U X : ℝ} {z : Site}

open Source.Tail.Band (Guard fits)
open Source.Tail.Outer (hole index)

def masked (F : Frame) (a r : ℝ) (z : Site) (f : Point 2 → ℝ) :=
  F.mask (hole r) z f (shift z (Source.Reference.scalar F a))

theorem terminal (hp : F.Ready S.P l) (hf : PositiveSource f A) (hr : 10^8 ≤ r)
    (hg : Guard F (hole r) (Source.Reference.scalar F a) X)
    (hk : prediction (Source.Reference.scalar F a) (index F r) ≤ K) (z : Site) :
    Paid (F.region z (r/10^7)) (F.site f) (masked F a r z f) (S.P.A*K) := by
  let Y : Price.Hole := ⟨z,index F r,Source.Reference.scalar F a,hg.1,hg.2.1,hg.2.2.1⟩
  have h₁ : 1 ≤ hole r := (one_le_div (by norm_num : (0:ℝ) < 10^8)).mpr hr
  have h₂ := zero_lt_one.trans_le h₁
  have hl : l ≤ hole r := by linarith only [h₁,hp.small]
  have hy := fits (hp.resolution.trans (by linarith only [hl] : l/2 ≤ hole r/2)) h₂ Y rfl
  have hs := hp.smooth
  refine Paid.extend ?_ (F.region_mono z (by unfold hole; linarith only [hr] : hole r ≤ r/10^7))
  refine Frame.mask_restore hs hf (Frame.covers_removed hs hp.large
    ((hp.radius.trans hp.room).trans hl) _ _) ?_
  exact (S.P.wall.alone Y (hy.inside hs) (Frame.site_nonneg hs (hf.blank F _ z).nonneg)
    (hy.blank_zero hs h₂)).mono (mul_le_mul_of_nonneg_left hk S.P.wall.pos.le)

theorem restore_charge (ha : 0 < a)
    (h : Paid (F.region z (r/10^7)) (F.site f)
      (F.insert t z f ω - F.mask (r/10^8) z f (shift z F.A)) (K*H*a*d*r^δ)) :
    Paid (F.region z (r/10^7)) (F.site f)
      (sensor F a t z ω false f - masked F a r z f) (K*H*d*r^δ) := by
  have he := h.smul a⁻¹
  rw [smul_sub,abs_of_pos (inv_pos.mpr ha),
    show a⁻¹*(K*H*a*d*r^δ) = K*H*d*r^δ by field_simp] at he
  change Paid _ _ (a⁻¹ • F.insert t z f ω -
    F.mask (r/10^8) z f (shift z (a⁻¹ • F.A))) _
  rw [QFTInfra.LatticeMaximalCorrelation.shift_smul,Frame.mask_smul]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Fee
end
