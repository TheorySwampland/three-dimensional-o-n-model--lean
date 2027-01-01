module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The rough angular exponent is chosen before the derivative order.
The length loss, by contrast, may depend on that order. -/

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


theorem finite (T : Design ν G) (m : ℕ) :
    ∃ C₀ ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∀ τ : Rates,
      Source.Room G δ C₀ τ.b τ.b₄ τ.b₂ τ.b_f τ.b_h τ.b_x τ.C →
        Fine τ G T.Y.μ T.e T.Y.σ (ratioCost m) := by
  obtain ⟨C₀,hC,h⟩ := Stamp.admits G T.Y.fraction.1 T.Y.holder.1 T.small
  exact ⟨C₀,hC,h _ (ratio_one m)⟩

theorem rough (s : Scene hν hS hψ) : Balance.Rough s := by
  obtain ⟨T⟩ := design hν s.initial.g
  refine ⟨spatialPower T,spatial_one T,?_⟩
  intro k _
  obtain ⟨C₀,hC₀,δ,hδ,hr⟩ := finite T (k+1)
  refine ⟨C₀,hC₀,lengthPower T (k+1),length_one ..,fun D hD =>
    ⟨δ,hδ,Set.univ,isOpen_univ,Set.subset_univ _,?_⟩⟩
  intro κ hκ τ hτ
  let p := min T.e (κ/4)
  have hp : p ∈ Ioc (0:ℝ) T.e := ⟨lt_min T.small.1 (by positivity),min_le_left ..⟩
  obtain ⟨C,_,X,H,hH,ξ,hξ,N,hh⟩ := stages (s₀ := s) (T₀ := T) (hr τ hτ) hp
  refine ⟨max 1 (wideFee X D H),le_max_left ..,N,ξ,hξ,?_⟩
  intro z hz _ hn hv M F w B ρ L c x hd Ω g hΩ hs hj hg J hJ i
  have he := hh z hz hn hv B hd.positive hd.small
  refine ⟨he.regular hd.positive hΩ hg J i,?_⟩
  intro y hy v hw
  have h₁ : 4*p ≤ κ := by linarith only [show p ≤ κ/4 from min_le_right ..]
  have h₂ := he.full hD hκ h₁ hd hΩ (hs y hy) (limits hj y hy _) hg hJ i
    (k := k) le_rfl (fun _ => v) (fun _ => hw)
  exact h₂.trans (mul_le_mul_of_nonneg_right (Balance.measure_mono hd.positive
    (wide_pos (F := F) X hD hH).le (le_max_right ..) hd.size (length_one ..) le_rfl)
    (exp_pos _).le)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
