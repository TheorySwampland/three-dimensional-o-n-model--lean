module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Arrange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Each
import Mathlib.Tactic.Linarith

/-! Choose geometric losses once before choosing the parameters of a physical visit. -/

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


theorem available (Y : Shell ν B g) (hB : 1 ≤ B) (hν : IsFreeBoundaryState betaChi ν)
    (hj : 8*Y.η ≤ j) (hη : 8*Y.η ≤ 1/4)
    (hK : 1 ≤ K₀) (hC : 1 ≤ C₀) (hk : Kernel.Remote.Target ν B j K₀ C₀)
    (ha : Asymmetric.Target Y δ) (hs : Asymmetric.Single Y δ)
    (hh : Separated.Target Y ε)
    (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hv : 0 < β) (hb : β ≤ Y.η)
    (hx : 2*β ≤ δ) (he : 4*β ≤ ε) : Available Y β := by
  obtain ⟨b,U,t,K,L,h₀,h₁,h₂,hm⟩ := arrange Y hB hν hj hη hK hC hk
  obtain ⟨P,hP,e₁,he₁,h₃⟩ := direct ha
  obtain ⟨Q,hQ,e₂,he₂,h₄⟩ := one hs
  obtain ⟨I,hI,e₃,he₃,h₅⟩ := joined hh hP
  let E := max (max P Q) (max I C₀)
  have hl : P ≤ E := (le_max_left ..).trans (le_max_left ..)
  have hd₀ : 1 ≤ E := hP.trans hl
  refine ⟨E*6,by linarith only [hd₀],min (min e₁ e₂) (min e₃ (min b Y.η)),
    lt_min (lt_min he₁ he₂) (lt_min he₃ (lt_min h₀ Y.small.1)),?_⟩
  intro e h₆ p hp D hD
  obtain ⟨⟨h₇,h₈⟩,h₉,h₁₀⟩ := And.intro
    (le_min_iff.mp (h₆.2.trans (min_le_left ..))) (le_min_iff.mp (h₆.2.trans (min_le_right ..)))

  obtain ⟨k₀,hk₀,ht₀⟩ := h₃ e ⟨h₆.1,h₇⟩ p hp D hD
  obtain ⟨k₁,_,ht₁⟩ := h₄ e ⟨h₆.1,h₈⟩ p hp D hD
  let T := max k₀ (10^4*Y.W)
  have hT : 1 ≤ T := hk₀.trans (le_max_left ..)
  obtain ⟨k₂,_,ht₂⟩ := h₅ e ⟨h₆.1,h₉⟩ p hp D hD (2*T) (by linarith only [hT])
  let X := max (2*T) (max k₁ (max k₂ (max (10^4*K₀) (10^4*8^3))))
  have hX : Selected Y K₀ C₀ P Q I k₀ k₁ k₂ E T X := by
    refine ⟨le_max_right ..,le_max_left ..,hC,hK,hP,⟨hl,?_,?_,?_⟩,?_⟩
    · exact (le_max_right ..).trans (le_max_left ..)
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
    exact ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)),
      (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))),
      (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))⟩

  obtain ⟨N,hN⟩ := (hm e ⟨h₆.1,h₁₀⟩ p hp D).merge (ht₀.merge (ht₁.merge ht₂))
  refine ⟨multiplier Y U K L β * X^6,
    one_le_mul_of_one_le_of_one_le (multiplier_one Y h₂ hv) (one_le_pow₀ hX.large),N,?_⟩
  intro F hF W M a q l m hM hm₀ hw hs'
  subst ν
  obtain ⟨hm',hu',hv',hi'⟩ := hN F rfl W M a q l m hM hm₀ hw hs'
  exact complete hX hm' hd hv hb hx he hv' hu' hi'

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
