module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Weak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same remainder estimate applies with a scalar in the central
opening or with no insertion there. -/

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

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

namespace Weak
variable (h : Weak F z f f₀ c d J R M σ A C H)
include h

theorem estimate (D : Finset Site) (hd : F.CoversField (remnant F z f f₀ c d J R) D) :
    Price.mean D (F.site (core F c d J f))
      (fun η => |F.weight (remnant F z f f₀ c d J R) η-1|) ≤ H := by
  have hj := zero_lt_one.trans_le h.unit
  have hd' := zero_lt_one.trans_le h.size
  have ha := zero_lt_one.trans_le h.rich
  have hp : 0 < rate A J d := by unfold rate strength; positivity
  have hr := ((le_mul_of_one_le_left hp.le h.largeCost).trans h.weak).trans h.valid.2
  exact (h.allow rfl h.time ⟨h.smooth.1,h.smooth.2.trans (by norm_num)⟩
    h.base h.gap.toCompactSource h.gap.nonneg _ h.scale _ ⟨hp,hr⟩ h.volume_bound
    0 h.extent D hd).trans h.weak

theorem unit_price :
    Paid (wall F d) (F.site (core F c d J f))
      ((1:Observable)*(F.weight (remnant F z f f₀ c d J R)-1)) (1*H) := by
  rw [one_mul,one_mul]
  exact charge h.smooth.1 h.gap.toCompactSource h.residual_cover h.estimate

theorem scalar_price (hp : Price.Rate U) (hx : Guard F (hole d) X T)
    (hg : ∀ y, ‖y‖ ≤ hole d → core F c d J f y = 0)
    (hf : ∀ y, ‖y‖ ≤ hole d → f₀ y = 0)
    (he : U*prediction X (index F d) ≤ V) :
    Paid (wall F d) (F.site (core F c d J f))
      (X*(F.weight (remnant F z f f₀ c d J R)-1)) (V*H) := by
  have hu : 1 ≤ hole d := by unfold hole; linarith only [h.large]
  have hw : Center.Window F (hole d) := ⟨h.length,hu,h.smooth⟩
  have hz (y : Point 2) (hy : ‖y‖ ≤ hole d) : remnant F z f f₀ c d J R y = 0 := by
    have hy' := (h.first_le y).trans_eq (hf y hy)
    rw [remnant,Pi.sub_apply,hg y hy,sub_zero]
    exact le_antisymm hy' (h.first.nonneg y)
  exact (clear_price h.smooth.1 hp (zero_lt_one.trans_le hu) hw.tolerance hx h.inside
    h.base h.cover hg h.gap.toCompactSource h.residual_cover hz h.estimate).mono
      (mul_le_mul_of_nonneg_right he h.valid.1.le)

end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
