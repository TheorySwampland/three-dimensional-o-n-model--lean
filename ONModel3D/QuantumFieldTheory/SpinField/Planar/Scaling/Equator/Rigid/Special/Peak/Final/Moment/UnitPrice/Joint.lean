module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Equip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix both derivative rates before selecting the order of screening. -/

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

variable {Z T P N Y₁ Y₂ Z₁ Z₂ ε η C₀ C₁ K₀ K₁ δ γ : ℝ} {j b₀ : ℕ}

variable {Y₀ : Shell ν B G}

def Joint (Y₀ : Shell ν B G) (A : ℝ) :=
  ∃ C ≥ (1:ℝ), ∃ C₁ ≥ (1:ℝ), ∃ α > (0:ℝ), ∃ ε ∈ Ioc (0:ℝ) 1, ε ≤ Y₀.η/2 ∧
  ∃ n : ℕ, ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀, ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ),
    ∃ N ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ β E X : ℝ, Distance.Each Y₀ e p D
      (fun F h w M a q l m => Drift F M a p D →
        Ready F (h ▸ Y₀) w M a q p D l m e A E X K C α β n ∧ Baseline F w a m ε C₁ N)

theorem joint (ha : 1 ≤ A) (hs : Equipped Y₀ A) (hm : Marked Y₀) : Joint Y₀ A := by
  obtain ⟨C,hC,α,hα,β,hβ,n,V,hV,hv⟩ := hs
  obtain ⟨δ,hδ,C₀,h₀,U,hU,hu⟩ := endpoints hm
  obtain ⟨Z,hZ,hz⟩ := bridge Y₀ n hα (portion_mem hC hβ)
  obtain ⟨P,hP,hp⟩ := focus
  let ε := min (β/2) (min δ (Y₀.η/2))
  have hi := Y₀.small.1
  have hh := hβ.1
  have he₁ : ε ≤ β/2 := min_le_left ..

  have he₂ : ε ≤ δ := min_le_of_right_le (min_le_left ..)
  have he₃ : ε ≤ Y₀.η/2 := min_le_of_right_le (min_le_right ..)
  refine ⟨C,hC,max (1000*C) C₀,h₀.trans (le_max_right ..),α,hα,ε,
    ⟨by unfold ε; positivity,by linarith only [hβ.2,he₁]⟩,he₃,n,min V U,by positivity,?_⟩
  intro e he p hs D hd
  obtain ⟨hv',hu'⟩ := le_min_iff.mp he.2
  obtain ⟨E,X,K,hk,hw⟩ := hv e ⟨he.1,hv'⟩ p hs D hd
  obtain ⟨N₀,hn,hd'⟩ := hu e ⟨he.1,hu'⟩ p hs D hd
  obtain ⟨M₀,hM⟩ := hw.merge hd'
  have ht := Chart.tariff_pos ha
  have ht' : 0 ≤ common P (Chart.tariff A) Z K :=
    le_max_of_le_right (by unfold outward; positivity)
  refine ⟨common P (Chart.tariff A) Z K + N₀,by linarith only [hn,ht'],K,hk,β,E,X,M₀,?_⟩
  intro F hF w M a q l m hM' hmm hww hss hd
  subst ν
  obtain ⟨h₁,h₂⟩ := hM F rfl w M a q l m hM' hmm hww hss
  exact ⟨h₁ hd,(h₁ hd).baseline hz hZ hp hP (h₂ hd) hn he₁ he₂
    (le_max_left ..) (le_max_right ..)⟩

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
