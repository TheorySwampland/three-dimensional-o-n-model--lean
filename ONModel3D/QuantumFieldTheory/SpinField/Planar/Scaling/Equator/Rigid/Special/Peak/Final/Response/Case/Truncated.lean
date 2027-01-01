module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Physical
import Mathlib.Tactic.Positivity

/-! The fixed-interval two-parameter estimate on the shortened window. -/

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


variable {S : LatticeFamily} {ψ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hψ : ψ ≠ 0}
    {s₀ : Scene hν hS hψ} {T₀ : Design ν s₀.initial.g}


theorem shortened (s : Scene hν hS hψ) : Short s := by
  obtain ⟨T⟩ := design hν s.initial.g
  obtain ⟨C₀,hC₀,δ,hδ,hr⟩ := finite T 8
  refine ⟨C₀,hC₀,nearPower T 8,near_one ..,fun D hD =>
    ⟨δ,hδ,Set.univ,isOpen_univ,Set.subset_univ _,?_⟩⟩
  intro τ hτ
  obtain ⟨C,_,X,H,hH,ξ,hξ,N,hh⟩ := stages (s₀ := s) (T₀ := T) (hr τ hτ)
    (show T.e ∈ Ioc (0:ℝ) T.e from ⟨T.small.1,le_rfl⟩)
  refine ⟨max 1 (shortFee X D H),le_max_left ..,N,ξ,hξ,?_⟩
  intro z hz _ hn hv M F w B hb L c x hd ℓ hℓ ht _ _ Ω g hΩ hs hj hg i k hk V hV
  have he := hh z hz hn hv B hd.positive hd.small
  have h₁ := he.short hD hb hd hℓ ht hΩ (hs 0 (by simp)) (hj 0 (by simp)) hg i
    (Nat.succ_le_succ hk) V hV
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
    (rpow_nonneg (le_trans (by norm_num) hℓ) _))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
