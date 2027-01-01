module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Actual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same choice of exponent applies to the asymmetrically placed
pair and to the single mark at any permitted site. -/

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

theorem single_of_excess {S : Shell ν B G} {h : Rule S} (hb : 1 ≤ B)
    (he : Excess h (δ/8)) : Single S δ := by
  obtain ⟨C,hC,K,hK,e₀,he₀,N,hv⟩ := visit hb he
  have hk : 1 ≤ 4^5*K^6 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  refine ⟨6*C,by linarith only [hC],e₀,he₀,fun e hi p hp D _ => ⟨_,hk,N,?_⟩⟩
  intro F hF w M a q l m hM hP _ _ _ hw _ A hA c f ω hf hg z hz hc H hH hm v hv'
  subst ν
  obtain ⟨β,j,x⟩ := hv F rfl hp hM hP (hw.trans hi.2) A hA
  have hr := x.moved hf hg hz hc hH hm hv'
  rwa [show 8*(δ/8) = δ by ring] at hr

theorem both (hν : IsFreeBoundaryState betaChi ν) (hb : 1 ≤ B) (S : Shell ν B G) :
    ∃ δ₀ > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) δ₀, Target S δ ∧ Single S δ := by
  obtain ⟨h⟩ := rule hν hb S
  obtain ⟨δ₀,hδ,hh⟩ := h.excess
  exact ⟨δ₀,hδ,fun δ hd =>
    ⟨result_of_excess hb (hh δ hd),single_of_excess hb (hh δ hd)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
