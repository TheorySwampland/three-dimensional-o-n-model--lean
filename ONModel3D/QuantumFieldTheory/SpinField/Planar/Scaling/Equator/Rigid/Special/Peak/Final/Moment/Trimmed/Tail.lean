module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Wide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Extract a marked tail estimate with the exponent fixed before
the requested order and with a movable lower radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

open Source.Cloud (leg)
open Source.Insertion (cov)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G}
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {O : Set (FieldLaw 2)} {N : ℕ} {W b t u : ℝ}

open Guard (Scope)
open Moment.Trial (Tails)

variable {mode : Endpoint.Mode}

open UnitPrice (Ready high)
variable {X A d β η P T V N₀ : ℝ} {b' : Point 2 → ℝ}

def TailAt (F : Frame) (w : Window) (a d R T η : ℝ) :=
  ∀ L c x, Range 1 1 L c x d → ∀ ω, Shape 1 1 L c ω →
    ∀ U ≥ R, high R T 1 L c x ≤ U → Long F w a (UnitPrice.profile F w ω) ω U η

theorem charged {Y₀ : Shell ν B G} (h : ChargedTail Y₀) :
    ∃ η > (0:ℝ), ∃ T ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e,
      ∀ C ≥ (1:ℝ), ∃ K ≥ (1:ℝ), Distance.Each Y₀ e p C
        (fun F _ w _ a _ _ d => TailAt F w a d K T η) := by
  obtain ⟨η,hη,T,hT,e₀,he₀,h⟩ := h
  refine ⟨η,hη,T,hT,e₀,he₀,?_⟩
  intro e he p hp C hC
  obtain ⟨K,hK,N,h⟩ := h e he p ⟨hp.1,hp.2.trans he.2⟩ C hC
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l d hn _ hi hw L c x hr ω hs U hu hv R hR mode J hJ i
  have hz : Test 1 x 0 := by
    refine ⟨?_,fun _ => by simp,fun _ _ => ?_⟩
    · exact fun _ h => False.elim (h rfl)
    simp only [Pi.zero_apply,sub_zero,abs_zero]
    positivity
  have hh := h F hF w M a q l d hn hi hw.domain hw.field hw.outer hw.tiny hw.extra
    1 L c x hr ω 0 hs (hz.wide hr.size c) le_rfl 0 ⟨le_rfl,zero_le_one⟩ ω
    (fun _ => by rw [sub_self,abs_zero]; norm_num) R (hv.trans hR) mode (Trim.late F R J)
  rw [zero_smul,add_zero] at hh
  have hb : Endpoint.Bound F mode (Trim.late F R J) := by
    intro z
    have he : |Trim.late F R J z| ≤ 1 := by
      unfold Trim.late
      split
      · exact hJ z
      simp
    refine he.trans ?_
    unfold Endpoint.factor
    split
    · exact one_le_rpow (depth_one _) (by norm_num)
    exact le_rfl
  have hp := zero_lt_one.trans_le (hK.trans (hu.trans hR))
  refine (hh hb ?_ i).trans (mul_le_mul_of_nonneg_right hu (by positivity))
  intro z hz
  by_contra! hh'
  exact hz (ite_eq_right (not_lt.mpr hh'.le))

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
