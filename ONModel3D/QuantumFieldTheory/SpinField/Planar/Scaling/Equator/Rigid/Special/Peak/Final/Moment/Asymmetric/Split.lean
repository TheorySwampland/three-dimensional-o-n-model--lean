module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Reach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! After removing the vacuum contribution from a core weight, only
the internally averaged scalar component can pair with the two marks. -/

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

theorem scalar_product (hx : IsScalarProbe X) (hy : IsScalarProbe Y) :
    IsScalarProbe (X*Y) := by
  obtain ⟨i,hi⟩ := hx.supported
  obtain ⟨j,hj⟩ := hy.supported
  refine ⟨hx.bounded.mul hy.bounded,⟨max i j,?_⟩,?_⟩
  · intro σ τ he
    exact congrArg₂ (· * ·) (dependsOn_box_mono (le_max_left ..) hi he)
      (dependsOn_box_mono (le_max_right ..) hj he)
  intro O σ τ he
  exact congrArg₂ (· * ·) (hx.orthogonal O σ τ he) (hy.orthogonal O σ τ he)

theorem split (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hx : IsScalarProbe X) (hy : IsScalarProbe Y) (hg : CompactSource g) :
    Source.Expansion.raw F g (X*Y)-F.mass g*Gap.pairing F.ν X Y =
      Gap.pairing F.ν (X*reduced F.ν (F.weight g)) Y := by
  have hw := Frame.covered_weight hρ hg
  have hh := scalar_product hx hy
  have he : Source.Expansion.raw F g (X*Y) = Gap.pairing F.ν (F.weight g) (X*Y) := by
    unfold Source.Expansion.raw Gap.pairing
    exact integral_congr_ae (.of_forall fun _ => mul_comm ..)
  rw [he,pairing_average hν hw hh]
  unfold Gap.pairing
  rw [← integral_const_mul]
  erw [← integral_sub ((hw.internalAverage.mul hh.bounded).integrable F.ν)
    ((hh.bounded.integrable F.ν).const_mul _)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [Pi.mul_apply,reduced,Construction.Mesh.Grid.centered,mean_average hν hw,Frame.mass]
  ring

theorem residual (hρ : 0 < F.ρ) (hg : CompactSource g) (hf : CompactSource f)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    Source.Expansion.raw F f (X*Y) - Source.Expansion.raw F g (X*Y) =
      Gap.pairing F.ν (X*(F.weight (f-g)-1)*F.weight g) Y := by
  have hv := hx.mul hy
  rw [Source.Expansion.raw,Source.Expansion.raw]
  erw [← integral_sub ((hv.mul (Frame.covered_weight hρ hf)).integrable F.ν)
    ((hv.mul (Frame.covered_weight hρ hg)).integrable F.ν)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  have he : F.weight (f-g) η * F.weight g η = F.weight f η := by
    simp only [Frame.weight,Frame.field_sub hρ hf.integrable hg.integrable,
      Pi.sub_apply,← exp_add,sub_add_cancel]
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  rw [← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
