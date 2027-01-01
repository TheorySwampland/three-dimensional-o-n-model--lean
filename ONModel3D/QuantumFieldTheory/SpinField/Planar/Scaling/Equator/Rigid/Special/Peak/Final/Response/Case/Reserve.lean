module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Run
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Express a sampled frame in the original and the working units
using a single choice of the scale rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}

open Moment.Stamp (Fine margin)



theorem ratio_one (m : ℕ) : 1 ≤ ratioCost m := by
  unfold ratioCost
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem reserve (h : Fine τ G μ e σ (ratioCost m)) (hd : 5 ≤ margin τ M)
    (hb : 1 ≤ B) (hl : |log B| ≤ margin τ M) : Motion τ M B σ m := by
  have hr := h.room
  have ht := h.high
  refine ⟨h.sufficient hd,h.lower,h.inner,h.field,h.narrow,h.outside,h.fine,
    h.cost,hd,?_,hb,(le_abs_self _).trans hl,?_,h.rate⟩
  · linarith only [h.slow_outer]
  linarith only [hr,ht]

theorem horizon_tends (h : Fine τ G μ e σ (ratioCost m)) :
    Tendsto (horizon τ) atTop atTop := by
  exact tendsto_exp_atTop.comp
    ((tendsto_id.const_mul_atTop h.high).const_mul_atTop (by norm_num : (0:ℝ) < 16))

theorem stage (h : Fine τ G T.Y.μ T.e T.Y.σ (ratioCost m))
    (hm : 5 ≤ margin τ M) (hM : X.Z ≤ horizon τ M) (hb : 0 < B) (hl : |log B| ≤ margin τ M)
    (hH : 1 ≤ H)
    (hd : ∀ B > (0:ℝ), |log B| ≤ M/8 →
      DriftBound (Unit.frame F B) (Unit.total a B p) (M/2) H (slopeRate m) m)
    (ht : threshold X ≤ M/2)
    (hw : ∀ B > (0:ℝ), |log B| ≤ margin τ M →
      Widths (Moment.shifted τ M B) G T.Y.μ T.e (margin τ M) (M/2) ∧
      Packet (Unit.frame F B) T.Y (Moment.shifted τ M B) (M/2)
        (Unit.total a B p) q₀ p C (Moment.small τ M B)) :
    Stage F X τ M B a q₀ H := by
  have hu := h.stages (h.sufficient hm)
  obtain ⟨wh,ph⟩ := hw B hb hl
  obtain ⟨w₀,p₀⟩ := hw 1 one_pos (by rw [log_one,abs_zero]; exact hu.1)
  have hh := hd 1 one_pos (by rw [log_one,abs_zero]; exact hu.1.trans hu.2.2.2)
  have he := Stamp.one_packet p₀
  have hs : Moment.small τ M 1 = (band τ M).v := by
    rw [Moment.small,log_one,zero_div,sub_zero]
    rfl
  refine ⟨hm,⟨hs.symm ▸ he,ht,?_⟩,⟨ph,ht,wh.tiny⟩,wh,
    fun hb' => reserve h hm hb' hl,hM,?_,hd B hb (hl.trans hu.2.2.2),hH⟩
  · rw [Stamp.one_shift] at w₀
    exact w₀.tiny
  simpa only [Unit.frame,Unit.total,Unit.stretch,log_one,add_zero,div_one,one_pow,
    one_smul,abs_zero,mul_zero,exp_zero,mul_one] using hh

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
