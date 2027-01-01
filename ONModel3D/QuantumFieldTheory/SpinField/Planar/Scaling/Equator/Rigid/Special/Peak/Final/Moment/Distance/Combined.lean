module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Driver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered first moment decays faster than inverse volume once the center passes the calibration threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {η U j N T C₀ K₀ : ℝ}

variable (m : Driver F S W M a q p D l b U η T K L j K₀ C₀)
    (y : Field F W ω c a H β)

include m y

theorem combined (hf : PositiveSource f B) (hs : Decay S.σ A c f)
    (e : Costs F W a B S.σ δ ε A t X)
    (hc : depth c ≤ W.L) (hx : X ≤ depth c)
    (hb : β ≤ S.η) (hβ : 2*β ≤ δ) (he : 4*β ≤ ε)
    (hA : 1 ≤ A)
    (hn : 10^4*(K₀*A^C₀) ≤ X) (ha : 10^4*(8^3*A) ≤ X)
    (hw : 10^4*S.W ≤ t) (ht : t ≤ X)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    |centered F W f ω J i| ≤
      (anchor S U K L K₀ C₀ A + charge β (gross X t)) * H^2 * a^2 * depth c ^ (-3-β) := by
  let R := depth c/10^4
  let r := R/S.W
  have hD : depth c = 10^4*R := by unfold R; ring
  have h₀ : S.W ≤ R := by linarith only [hw,ht,hx,hD]
  have hp : 0 < S.W := by linarith only [S.wide.2]
  have hd : S.W*r = R := mul_div_cancel₀ _ hp.ne'
  have h₁ : 1 ≤ r := (one_le_div hp).mpr h₀
  have hy : Sparse.Flat F S c f A R :=
    ⟨hf,hs,hA,h₀,hD.ge,by linarith only [ha,hx,hD]⟩

  have hi := inner m y hy hb (by linarith only [hn,hx,hD]) hc hD
    (m.stage.width.trans h₁) hd.le hj i
  have hr : depth c/(2*t) ≤ r := by
    have ht' := e.range
    rw [div_le_iff₀ (by positivity)]
    rw [hD,← hd]
    linarith only [mul_le_mul_of_nonneg_right hw (zero_le_one.trans h₁),
      mul_nonneg (zero_le_one.trans ht') (zero_le_one.trans h₁)]
  have ho := outer m y hf hs e hc hx hβ he hr hj i
  rw [split_centered F W f ω J i r]
  exact (abs_add_le ..).trans ((add_le_add hi ho).trans_eq (by unfold charge; ring))

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
