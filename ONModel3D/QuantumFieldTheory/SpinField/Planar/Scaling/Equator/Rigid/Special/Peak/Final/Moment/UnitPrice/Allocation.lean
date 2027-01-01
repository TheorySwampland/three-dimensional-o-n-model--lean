module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Dilution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose resources once for the entire interval of admissible geometric parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {Y₀ : Shell ν B G} {C₁ C₂ C₃ K₁ K₂ K₃ : ℝ}
open Filter

def Allocation (Y₀ : Shell ν B G) (A C α β e p D : ℝ) (n : ℕ) :=
  ∃ E X K : ℝ, 1 ≤ K ∧ Distance.Each Y₀ e p D
    (fun F h w M a q l m => Drift F M a p D →
      Ready F (h ▸ Y₀) w M a q p D l m e A E X K C α β n)

def Equipped (Y₀ : Shell ν B G) (A : ℝ) :=
  ∃ C ≥ (1:ℝ), ∃ α > (0:ℝ), ∃ β ∈ Ioc (0:ℝ) (1/2),
    ∃ n : ℕ, ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e,
      ∀ D ≥ (1:ℝ), Allocation Y₀ A C α β e p D n

theorem allocate (ho : Optics.Constants ν A) (hb : Chart.plain A+1 ≤ B) (hB : 1 ≤ B)
    (hσ : Y₀.σ ≤ 1/8) (hh : β ∈ Ioc (0:ℝ) (1/2)) (hi : 4*p ≤ β/2)
    (he : 12*e ≤ 1) (hp : p ≤ 1/32000) (hy : 0 < α)
    (hn : 65 ≤ (n:ℝ)*(Y₀.σ/2))
    (h₁ : 1 ≤ C₁) (h₂ : 1 ≤ C₂) (_h₃ : 1 ≤ C₃)

    (hc₁ : 6*C₁ ≤ C) (hc₂ : C₂ ≤ C) (hc₃ : C₃ ≤ C)
    (hs₁ : 1 ≤ K₁) (hs₂ : 1 ≤ K₂) (hs₃ : 1 ≤ K₃)
    (hc : Distance.Each Y₀ e p D
      (fun F _ w _ a _ _ _ => Distance.Complete F w a B Y₀.σ β K₁ C₁))
    (hj : Distance.Each Y₀ e p D (fun F _ w _ a _ _ m => Outer F w a m K₂ C₂))
    (ht : Distance.Each Y₀ e p D (fun F _ w _ a _ _ m => Remote F w a m K₃ C₃ K₃ α)) :
    Allocation Y₀ A C α β e p D n := by
  obtain ⟨X,hX,hex⟩ := Near.passage Y₀ D
  obtain ⟨N,hr⟩ := eventually_atTop.mp
    (Trial.resources Y₀ D (Chart.price A) hX.le (zero_le_one.trans hs₃) (sq_nonneg Y₀.P.C))
  obtain ⟨K,hk,h₀,h₄,h₅,h₆,h₇,h₈,h₉⟩ : ∃ K : ℝ, B ≤ K ∧ 2000 ≤ K ∧ exp 5 ≤ K ∧
      D*exp 2 ≤ K ∧ N ≤ K ∧ K₁*Chart.expense A 1^C₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K := by
    apply Filter.Eventually.exists (f := atTop)
    filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (2000:ℝ),
        eventually_ge_atTop (exp 5),eventually_ge_atTop (D*exp 2),eventually_ge_atTop N,

        eventually_ge_atTop (K₁*Chart.expense A 1^C₁),eventually_ge_atTop K₂,
        eventually_ge_atTop K₃] with v v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈
    exact ⟨v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈⟩
  obtain ⟨R,hR⟩ := hc.merge (hj.merge ht)
  refine ⟨K₃,X,K,hB.trans hk,R,?_⟩
  intro F hF w M a q l m hM hm hw hs hd
  subst ν
  obtain ⟨hu,hv,hz⟩ := hR F rfl w M a q l m hM hm hw hs
  have hi' := hw.inner.trans hs.tiny
  refine ⟨ho,hb,hB,hk,h₀,h₄,h₅,h₂.trans hc₂,he,hp,hi,hh,hy,hn,hm,hw,hs,hd,
    fun _ hu => hr _ (h₆.trans hu),hex rfl hw (by linarith only [hi',he]),
    ?_,extend_outer hv hs₂ h₈ hc₂,extend_remote hz hs₃ h₉ hc₃⟩
  exact apply_dilution ho hb hσ hw hs hm he hh hi hs₁ h₁ h₇ hc₁ hu

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
