module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Deck
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pool

/-! Pool the original microscopic sources at the north pole. The only
conversion factor is the homogeneous product of their leg ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Letter

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Registration (Model)
open Footprint (SeedPair)
open Atlas (Cell Resolution)
open Atlas.Column (Index)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c σ₀) (k : ℕ) (s : Resolution) (N : ℕ)

local notation "U" => low Q Δ p
local notation "I" => Index Q Δ p
local notation "Y" => Cell (s.width N)
local notation "Z" => Fin (s.count N)
local notation "R" => Micro.action sp p j.scale
local notation "L" => (Atlas.number (s.width N))

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Network.Flow.Slot (Local)
open Atlas.Column (windowRadius)
open Mixed (Graph)
open Mark (Leg word token)
open QFTInfra.Foundation (Point radius)

variable {K : ℝ} (hscale : σ₀ = (128*K)⁻¹) (g : Arm.Geometry M K)
    (l : Patch.Mesh M K (s.width N)) (i : Fin (s.count N))
    (w : Local X.F u)

local notation "ρ" => (l.pitch g)
local notation "x₀" => L i

open Finset

variable (S : Finset (Fin (s.count N))) (y : ↥S → Local X.F u)

local notation "bundle" => (fun r : ↥S => mountedGraph j g l (L r.val) (y r))

open Mixed.Terminal (Same)
open Critical.Interaction (Kernel)

section

variable {J : Type} [Fintype J]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem pool_word (V : J → Graph) (a : Atlas.Space) :
    word ℝ ((pool V).place a) = ∏ r, word ℝ ((V r).place a) := by
  let P := fun i : Fin (pool V).word.1 => token ℝ (Mixed.item ((pool V).pole i) a
    ((pool V).word.2 i)).pin
  refine (Equiv.prod_comp (position V) P).symm.trans ?_
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun r _ => prod_congr rfl fun i _ => ?_
  dsimp only [P]
  rw [pool_pole,pool_item]
  rfl

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem pool_plain (V : J → Graph) (h : ∀ r, Plain (V r).word) : Plain (pool V).word := by
  intro r
  obtain ⟨⟨a,i⟩,rfl⟩ := (position V).surjective r
  rw [pool_item]
  exact h a i

end

include hscale in
theorem joint (hf : Fit F) (b : Mark.Book κ) (D : Module.End ℝ (κ → ℝ))
    (H : Kernel 2) (δ : ℝ) :
    Grade.law H δ (∏ r : ↥S, s.deck N r.val (y r).val) =
      (∏ r : ↥S, ((σ₀/j.a.val)^δ)^(y r).val.1) *
        (pool bundle).value Atlas.north b (Grade.law H δ) D F := by
  have he := (Same.product (a := univ) (fun r : ↥S => fun _ =>
    deck j s N hscale g l r.val (y r) H δ)).finish
  have hp : Plain (pool bundle).word :=
    pool_plain bundle (fun r => plain j s N hscale g l r.val (y r))
  rw [(pool bundle).plain Atlas.north b (Grade.law H δ) D hf
    ((pool bundle).preserves Atlas.north hp),pool_word]
  rw [map_smul,smul_eq_mul] at he
  exact he

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
