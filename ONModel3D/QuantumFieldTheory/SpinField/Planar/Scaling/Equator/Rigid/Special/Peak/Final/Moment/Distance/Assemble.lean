module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Setting
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three-center price is selected only after the threshold for the asymmetric estimates is known. -/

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


variable {ν : Construction.Mesh.Grid.Law} {e m ξ α U η T j K₀ C₀ C₁ K₁ : ℝ}
open Filter


theorem lift (ha : 1 ≤ A) (hc : C ≤ C₀) (hk : K ≤ K₀) (hK : 0 ≤ K₀) :
    K*A^C ≤ K₀*A^C₀ :=
  mul_le_mul hk (rpow_le_rpow_of_exponent_le ha hc) (by positivity) hK

theorem assemble (h : One F W a B σ δ K C) (v : Direct F W a B σ δ K₀ C₀)
    (j : Joined F W a B σ ε K₁ C₁ (2*T) C₀)
    (ha : 0 < a) (hd : δ ∈ Ioc (0:ℝ) (1/2))
    (hA : 1 ≤ A) (hT : t = T*A^C₀)
    (ht : 1 ≤ t) (hx : 2*t ≤ X)
    (hc : K*A^C ≤ X) (hp : K₁*A^C₁ ≤ X)
    (hm : K₀*A^C₀ ≤ t) (hb : t ≤ X) :
    Costs F W a B σ δ ε A t X := by
  have hu := zero_lt_one.trans_le ht
  refine ⟨ht.trans hb,ht,hd,?_,?_,?_⟩
  · intro c f ω hf hs hy z hz H hH h₀ u hh
    have hd' := depth_pos (F.position z-c)
    exact (h A hA c f ω hf hs z hz hy H hH h₀ u hh).trans (by gcongr)
  · intro c f ω hf hs z hz ht' H hH h₀ h₁ u hu v' hv
    have hd' := depth_pos c
    have hr := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le ht) hd') ht'
    have hg := ((mul_le_mul_of_nonneg_right hm hd'.le).trans ht')

    have hh := (v A hA c f ω hf hs z ⟨hg,hz⟩ H hH h₀ h₁ u hu v' hv).1
    have hn := hm.trans hb
    exact hh.trans (by gcongr)
  intro c f ω hf hs hy z hz h₀ h₁ h₂ H hH h₃ h₄
  have hv : 2*T*A^C₀ = 2*t := by rw [hT,mul_assoc]
  have hw : 1 ≤ ‖F.position z‖ :=
    ((one_le_div (by positivity : 0 < 2*t)).mpr (hx.trans hy)).trans h₁
  have hr : ‖F.position z‖ ≤ depth c*(2*T)*A^C₀ := by
    rw [mul_assoc,hv]
    exact h₂.trans (by nlinarith only [hu,depth_pos c])
  have hi := j A hA c f ω hf hs z (hp.trans hy) (by rw [hv]; exact h₀)
    (by rw [hv]; exact h₁) hr ⟨hw,hz⟩ H hH h₃ h₄
  have hd' := depth_pos c
  exact hi.trans (by gcongr)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
