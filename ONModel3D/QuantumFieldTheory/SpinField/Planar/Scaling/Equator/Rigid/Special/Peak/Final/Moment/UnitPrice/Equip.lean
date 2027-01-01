module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the interpolation degree and the admissible range of rates before the visit. -/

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

variable {Y₀ : Shell ν B G}

theorem equipped (ho : Optics.Constants ν A) (hb : Chart.plain A+1 ≤ B) (hB : 1 ≤ B)
    (hσ : Y₀.σ ≤ 1/8) (hh : β ∈ Ioc (0:ℝ) (1/2))
    (hd : Distance.Available Y₀ β) (hj : OuterMoment Y₀) (hr : TailMoment Y₀) :
    Equipped Y₀ A := by
  obtain ⟨C₁,h₁,e₁,he₁,hu⟩ := hd
  obtain ⟨C₂,h₂,e₂,he₂,hv⟩ := beyond hj
  obtain ⟨α,hα,C₃,h₃,e₃,he₃,hw⟩ := distant hr
  have hs := Y₀.holder.1
  obtain ⟨n,hn⟩ := exists_nat_gt (65/(Y₀.σ/2))
  have hn' := (div_lt_iff₀ (by positivity)).mp hn
  have hv' := hh.1
  let C := max (6*C₁) (max C₂ C₃)
  have hc₁ : 6*C₁ ≤ C := le_max_left ..
  have hc₂ : C₂ ≤ C := le_max_of_le_right (le_max_left ..)
  have hc₃ : C₃ ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨C,h₂.trans hc₂,α,hα,β,hh,n,
    min (min e₁ (min e₂ e₃)) (min (1/32000) (β/8)),by positivity,?_⟩
  intro e he p hp D hD
  obtain ⟨hu₀,hv₀⟩ := le_min_iff.mp he.2

  obtain ⟨hu₁,hu'⟩ := le_min_iff.mp hu₀
  obtain ⟨hu₂,hu₃⟩ := le_min_iff.mp hu'
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp hv₀
  obtain ⟨K₁,hs₁,hc⟩ := hu e ⟨he.1,hu₁⟩ p hp D hD
  obtain ⟨K₂,hs₂,hj'⟩ := hv e ⟨he.1,hu₂⟩ p hp D hD
  obtain ⟨K₃,hs₃,ht⟩ := hw e ⟨he.1,hu₃⟩ p hp D hD
  exact allocate ho hb hB hσ hh (by linarith only [hp.2,hv₂]) (by linarith only [hv₁])
    (hp.2.trans hv₁) hα hn'.le h₁ h₂ h₃ hc₁ hc₂ hc₃ hs₁ hs₂ hs₃ hc hj' ht

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
