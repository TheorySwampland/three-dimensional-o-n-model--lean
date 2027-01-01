module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pair estimate holds for every sufficiently small requested
excess and for both independent insertion radii. -/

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

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

theorem result_of_excess {S : Shell ν B G} {h : Rule S} (hb : 1 ≤ B)
    (he : Excess h (δ/8)) : Target S δ := by
  obtain ⟨C,hC,K,hK,e₀,he₀,N,hv⟩ := visit hb he
  refine ⟨C,hC,e₀,he₀,fun e hi p hp D _ => ⟨K,hK,N,?_⟩⟩
  intro F hF w M a q l m hM hP _ _ _ hw _ A hA c f ω hf hg z R hz H hH h₀ h₁ u hu v hv'
  subst ν
  obtain ⟨β,j,x⟩ := hv F rfl hp hM hP (hw.trans hi.2) A hA
  have hh : ‖F.position z‖ ≤ 6*w.L :=
    hz.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans (hP.test.trans hP.edge)))
  have hr := (x.chart hf hg ⟨hz.1,hh⟩ hH h₀ h₁ hu hv').reading x.fee
  rwa [show 8*(δ/8) = δ by ring] at hr

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hb : 1 ≤ B) (S : Shell ν B G) :
    ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) δ₀, Target S δ := by
  obtain ⟨h⟩ := rule hν hb S
  obtain ⟨δ₀,hδ,hh⟩ := h.excess
  exact ⟨δ₀,hδ,fun δ hd => result_of_excess hb (hh δ hd)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
