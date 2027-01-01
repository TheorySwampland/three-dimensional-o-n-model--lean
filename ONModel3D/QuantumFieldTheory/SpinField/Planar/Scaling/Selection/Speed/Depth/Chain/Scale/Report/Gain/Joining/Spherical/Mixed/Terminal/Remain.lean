module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Apply
import Mathlib.Tactic.Linarith

/-! Locate the transformed inner pattern below the first surviving
sphere and inside the original branch envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

structure Bracket (F : Frame κ) (q u : Sphere) (i : ℕ) : Prop where
  center : u.1 = q.1
  lower : q.2.val * F.ratio.val^i ≤ u.2.val
  upper : u.2.val ≤ (pitch F q).2.val * F.ratio.val^i

theorem Bracket.before (F : Frame κ) (q : Sphere) (i : ℕ) :
    Bracket F q (Book.sphere F.ratio q i) i :=
  ⟨rfl,le_rfl,mul_le_mul_of_nonneg_right (pitch_range F q).1
    (pow_nonneg F.ratio.property.le _)⟩

theorem Bracket.after (F : Frame κ) (q : Sphere) (i : ℕ) :
    Bracket F q (Book.sphere F.ratio (pitch F q) i) i :=
  ⟨rfl,mul_le_mul_of_nonneg_right (pitch_range F q).1
    (pow_nonneg F.ratio.property.le _),le_rfl⟩

theorem Bracket.low (hu : Bracket F q u i) : q.2.val ≤ u.2.val :=
  (le_mul_of_one_le_right q.2.property.le (one_le_pow₀ F.ratio_ge)).trans hu.lower

theorem Bracket.high (hu : Bracket F q u i) (hi : i ≤ n) :
    u.2.val ≤ F.period * (q.2.val*F.ratio.val^n) := by
  rw [← mul_assoc]
  exact hu.upper.trans (mul_le_mul (pitch_range _ _).2 (pow_le_pow_right₀ F.ratio_ge hi)
    (pow_nonneg F.ratio.property.le _) (mul_pos F.period_pos q.2.property).le)

theorem Fore.before (h : Fit F) (hu : Bracket F q u i) (hp : Fore F K₀ u x₀) :
    radius (x₀.center-(Book.sphere F.ratio (pitch F q) (i+1)).1) +
      F.protect*x₀.last F.ratio.val <
      (Book.sphere F.ratio (pitch F q) (i+1)).2.val/F.protect := by
  have hb : 2 * F.protect < F.ratio.val :=
    lt_of_le_of_lt (by nlinarith only [h.protect]) h.ratio
  have ha := mul_lt_mul_of_pos_left hb u.2.property
  have he := mul_le_mul_of_nonneg_right hu.upper F.ratio.property.le
  change radius (x₀.center-q.1)+_ < (pitch F q).2.val*F.ratio.val^(i+1)/F.protect
  rw [pow_succ,← mul_assoc,← hu.center]
  refine lt_of_le_of_lt (show _ ≤ 2*u.2.val by
    linarith only [hp.1.2,hp.2,show 0 < u.2.val from u.2.property]) ((lt_div_iff₀ h.pos).mpr ?_)
  linarith only [ha,he]

theorem Fore.attach (h : Fit F) (hu : Bracket F q u i) (hi : i ≤ n)
    (hk : 2*K₀ ≤ K) (hk' : 2*F.period ≤ K)
    (hv : ∃ j, v.2 j = Sum.inr (q.1,q.2,n)) (hp : Fore F K₀ u x₀) :
    At F K v (.inr (q.1,q.2,n)) x₀ := by
  have hl := le_mul_of_one_le_left (x₀.last_pos F.ratio_ge).le h.one
  have hr : radius (x₀.center-q.1) ≤ u.2.val := by rw [← hu.center]; exact hp.2
  have hc := hu.high hi
  have ha := mul_le_mul_of_nonneg_right hk x₀.first_pos.le
  obtain ⟨j,hj⟩ := hv
  refine ⟨?_,j,?_⟩
  · change radius (x₀.center-q.1)+_ ≤ F.protect*F.period*(q.2.val*F.ratio.val^n)
    rw [mul_assoc F.protect]
    exact (show _ ≤ 2*u.2.val by linarith only [hr,hp.1.2,show 0 < u.2.val from u.2.property]).trans
      (mul_le_mul (by linarith only [h.protect]) hc u.2.property.le h.pos.le)
  rw [hj]
  change (q.2.val ≤ K*x₀.first ∧ radius (x₀.center-q.1)+x₀.first ≤ K*x₀.first) ∧
    radius (x₀.center-q.1)+x₀.last F.ratio.val ≤ K*(q.2.val*F.ratio.val^n)
  have hb := mul_le_mul_of_nonneg_right hk' (mul_pos q.2.property (pow_pos F.ratio.property n)).le
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [ha,hp.1.1,hu.low,show 0 < u.2.val from u.2.property]
  · linarith only [ha,hp.1.1,hr,hl,hp.1.2,x₀.first_le F.ratio_ge,show 0 < u.2.val from u.2.property]
  linarith only [hl,hr,hc,hb,hp.1.2,show 0 < u.2.val from u.2.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Consume the surviving packet above either position of the split
without changing the mark price. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    [Algebra ℝ J] [Fintype κ]
    {χ : J →+ E} {b : Book κ} {v : Family}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H M a : ℝ} {U : Item → Prop} {m : Leg → J}

variable {K₀ : ℝ} {u : Sphere} {i n : ℕ} {Y : Space J}

theorem Pays.remain (h : Fit F) (hc : Rate χ C a) (hu : Bracket F q u i)
    (hi : i ≤ n) (hk : 2*K₀ ≤ K) (hk' : 2*F.period ≤ K)
    (hv : ∃ j, v.2 j = Sum.inr (q.1,q.2,n))
    (hp : Pays b L D F χ C a (Fore F K₀ u) r Y) :
    Pays b L D F χ C a (At F K v (.inr (q.1,q.2,n)))
      (C*a^(n-i)*r) (tail b L D F.ratio (pitch F q) (n+1) i Y) := by
  rw [tail,packet_apply]
  have ht : F.period ≤ K := by linarith only [hk',F.period_pos]
  rw [← Nat.succ_sub_succ_eq_sub n i]
  refine hp.packet h hc ((pitch_grid F q).next (i+1)) _ (fun _ hy => hy.before h hu)
    ?_ (fun _ hy => hy.attach h hu hi hk hk' hv)
  by_cases hh : i+1 ≤ n
  · exact suffix h ht hh hv
  rw [show n+1-(i+1) = 0 by omega]
  exact fun k => Fin.elim0 k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
