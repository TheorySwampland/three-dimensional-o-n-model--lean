module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the change in the partition function relative to the full
positive source. The center of the dyadic truncation may be any lattice site. -/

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

open Source.Expansion (raw)
open Source.Tail.Center (screen)
variable {V : ℝ}

theorem mass_eq (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) :
    F.mass g - F.mass f = Source.Expansion.raw F f (F.weight (g-f)-1) := by
  rw [Frame.mass,Frame.mass,Source.Expansion.raw,← integral_sub
    ((Frame.covered_weight hρ hg).integrable F.ν) ((Frame.covered_weight hρ hf).integrable F.ν)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [Pi.sub_apply,Pi.one_apply,sub_mul,one_mul,Frame.weight,
    Frame.field_sub hρ hg.integrable hf.integrable,← exp_add,sub_add_cancel]

theorem charge (hρ : 0 < F.ρ) (hg : CompactSource g) {I : Finset Site}
    (hh : F.CoversField g I)
    (he : ∀ D, F.CoversField g D → Price.mean D (F.site f)
      (fun η => |F.weight g η-1|) ≤ H) :
    Paid I (F.site f) (F.weight g-1) H := by
  apply Paid.direct ((Frame.covered_weight hρ hg).sub (.of_continuous continuous_const))
  · intro η τ ht
    exact congrArg (fun x => x-1) (hh.weight_support hρ hg.integrable ht)
  exact fun _ h => he _ (hh.mono h)

theorem mass_move (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hu : 0 < u) (hv : u ≤ v)
    (he : ∀ D, F.CoversField (F.band u v z f) D → Price.mean D (F.site (F.removed u z f))
      (fun η => |F.weight (F.band u v z f) η-1|) ≤ H) :
    |F.mass (F.removed v z f)-F.mass (F.removed u z f)| ≤ H*F.mass f := by
  have hg := hf.band F z hu hv
  obtain ⟨I,hi⟩ := F.covers_compact hg.compact
  have hh := charge hρ hg.toCompactSource hi he
  have hx := hf.removed F u z
  have hp := Frame.paid_mean hν hρ hx.toCompactSource hx.nonneg hh
  have hw := zero_lt_one.trans_le (Frame.mass_one hν hρ hx.toCompactSource hx.nonneg)
  change |Source.Expansion.raw F _ _ / F.mass _| ≤ _ at hp
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw] at hp
  rw [mass_eq hρ hx.toCompactSource (hf.toCompactSource.removed F v z),
    show F.removed v z f - F.removed u z f = F.band u v z f by
      unfold Frame.band Frame.blank; abel]
  exact hp.trans (mul_le_mul_of_nonneg_left
    (Frame.mass_mono hν hρ hx.toCompactSource hf.toCompactSource hx.nonneg
      (fun y => mul_le_of_le_one_right (hf.nonneg y) (Insertion.cut_mem _ _).2)) hh.nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
