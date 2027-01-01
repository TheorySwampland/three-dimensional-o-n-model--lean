module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Truncated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Keep the physical test and all sampling points in one open
neighborhood, chosen after the inverse power in the required error. -/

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


theorem recover (s : Scene hν hS hψ) (ht : TrimmedAt s) : TrimControl s := by
  obtain ⟨T⟩ := design hν s.initial.g
  obtain ⟨C₀,hC₀,δ,hδ,hr⟩ := finite T 8
  obtain ⟨A,hA,h⟩ := Polar.truncation (E := Point 2)
  obtain ⟨C₁,hC₁,P,hP,h₁⟩ := ht
  refine ⟨max C₀ C₁,hC₀.trans (le_max_left ..),max P (pairPower T 8),
    hP.trans (le_max_left ..),?_⟩
  intro D hD m
  obtain ⟨θ,hθ,O,ho,hO,h₂⟩ := h₁ (7*m)
  refine ⟨min δ θ,⟨lt_min hδ.1 hθ.1,(min_le_left ..).trans hδ.2⟩,O,ho,hO,?_⟩
  intro τ hτ
  have hs : s.Room τ δ C₀ := Balance.relax hτ (min_le_left ..) (le_max_left ..)
  obtain ⟨C,_,X,H,hH,ξ,hξ,N,hh⟩ := stages (s₀ := s) (T₀ := T) (hr τ hs)
    (show T.e ∈ Ioc (0:ℝ) T.e from ⟨T.small.1,le_rfl⟩)
  obtain ⟨K,hK,N',ζ,hζ,he⟩ := h₂ τ (Balance.relax hτ (min_le_right ..) (le_max_right ..))
  let W := A*(K+(pairFee X D H+pairFee X D H))
  refine ⟨max 1 W,le_max_left ..,max N N',min ξ ζ,lt_min hξ hζ,?_⟩
  intro z hz hu hn hv M F w B hb L c x hd ℓ hℓ h' hc hx Ω g hΩ hS' hj hg i k hk V hV
  have hp := hh z hz ((le_max_left ..).trans hn) (hv.trans (min_le_left ..))
    B hd.positive hd.small
  have hi := hp.error hD hb hd hℓ h' hc hx hΩ hS' hj hg i hk V hV hA h hK
    (fun y hy => he z hz hu ((le_max_right ..).trans hn) (hv.trans (min_le_right ..))
      B hb L c x hd ℓ hℓ h' hc hx _ _ (hS' y hy) hg i)
  exact hi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
    (rpow_nonneg (zero_le_one.trans hd.size) _)) (pow_nonneg (le_trans (by norm_num) hℓ) _))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
