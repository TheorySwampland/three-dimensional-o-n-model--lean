module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Visits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Certification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screened
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Intersect the two open sets after fixing all spatial exponents. -/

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

variable {S₀ : LatticeFamily} {p₀ : RealTest} {Y₀ : Shell ν B G}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp}

theorem settled (ha : 1 ≤ A) (hu : Joint Y₀ A) (hv : Cutoff s Y₀) : Settled s Y₀ := by
  obtain ⟨C,hC,C₁,h₁,α,hα,ε,hε,hη,n,V,hV,hy⟩ := hu
  obtain ⟨b₀,hb⟩ := screened s Y₀ ha hα n
  obtain ⟨C₂,h₂,U,hU,hx⟩ := hv
  let C₃ := max C₂ (max (C*b₀) (C₁+C))
  have hc : C₂ ≤ C₃ := le_max_left ..
  have hc' : C*b₀ ≤ C₃ := le_max_of_le_right (le_max_left ..)
  have hm : C₁+C ≤ C₃ := le_max_of_le_right (le_max_right ..)
  refine ⟨ε,hε.1,C₃,h₂.trans hc,min V U,by positivity,?_⟩
  intro e he j
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he.2
  obtain ⟨O₁,ho₁,hf₁,Z,hZ,R₁,hr⟩ := hb j
  obtain ⟨O₂,ho₂,hf₂,hs⟩ := hx e ⟨he.1,he₂⟩ j
  refine ⟨O₁ ∩ O₂,ho₁.inter ho₂,subset_inter hf₁ hf₂,?_⟩
  intro p hp D hd
  obtain ⟨K₂,hk,hs⟩ := hs p hp D hd
  obtain ⟨N,hN,K,hK,β,E,X,ht⟩ := hy e ⟨he.1,he₁⟩ p hp D hd
  let T := max K₂ (max (N*K) (max (N*20^j) (Z*K^b₀)))

  have hL : Limit C₁ C C₃ K N T Z ε Y₀.η b₀ j := by
    refine ⟨h₁,hC,hK,hN,hZ,hc',hm,?_,?_,?_,hε.1,hε.2,hη⟩
    · exact le_max_of_le_right (le_max_left ..)
    · exact le_max_of_le_right (le_max_of_le_right (le_max_left ..))
    exact le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  obtain ⟨R₂,hj⟩ := ht.merge hs
  refine ⟨T,hL.pos,max R₁ R₂,?_⟩
  intro F hF w M a q l m hM hm' hw hs' hd' hv'
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp hM
  obtain ⟨h₃,h₄⟩ := hj F hF w M a q l m hr₂ hm' hw hs'
  obtain ⟨h₅,h₆⟩ := h₃ hd'
  have h₇ := hr F hF w M a q p D l m e E X K C β hr₁ h₅
    (fun j ha hb => (hv' j ha hb).1)
  exact certify hL h₆ h₇ (h₄ hd' fun j ha hb => (hv' j ha hb).2)
    hk (le_max_left ..) hc

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
