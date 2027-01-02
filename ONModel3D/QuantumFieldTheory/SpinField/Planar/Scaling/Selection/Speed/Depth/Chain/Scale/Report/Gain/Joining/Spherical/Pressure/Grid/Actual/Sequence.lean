module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Sequence

/-! Use the same sequence of measured steps in the physical domain
and in both signed linear systems. Each entry can be inspected before
projection or transportation of its width index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Finset Network Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (Step allowance)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}
    {R C₁ L C₀ : ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "W" => Carrier.Common E
local notation "S" => Coupling.sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Registration.Patch.sizeFee F book θ C M
local notation "σ₀" => Coupling.spin (F' := X.F) (u := u)

open Spherical.Projection.Registration
open Coupling.Tower.Measurement (castOutlet)

variable (χ : Atlas.Resolution) (N : ℕ)
    {z : Plan M χ.b R C₁ L} (q : Config X sp M K s t v m C₀ z)
    (g₀ : Registration.Patch.Mesh M K (χ.width (N-N)))

local notation "Y₀" => χ.width (N-N)
local notation "F₀" => Spherical.Projection.Tower.Path.full χ N (le_refl 4)
local notation "σ" => (1/((χ.width (N-N)):ℝ))

open Pressure.Convolution.Raw (Priced)
variable {B : ℝ}
    (c : Priced t M (Cell.center (n := χ.width (N-N))) (1/((χ.width (N-N)):ℝ)) univ B)
local notation "ψ" => q.reading g₀ c
local notation "g₁" => q.mesh χ N g₀
local notation "a₁" => q.gate χ N g₀
local notation "h₁" => q.natural χ N g₀

namespace Config

def sequence (i : Fin N) :
    Step M (E) (U) (χ.width (N-i.succ.val)) χ.b z.ha z.k z.c z.D (allowance M χ.b)
      z.p z.δ R z.Z 1 L C₁ :=
  q.step ((g₁) i.succ.val) ((a₁) i.succ.val) (ψ)

theorem certified :
    Chamber.Certified χ N (q.sequence χ N g₀ c) v (m+1)
      (Coupling.coefficient X (S) M K (H) s C₀) K := by
  refine ⟨fun i => q.recorded ((g₁) i.succ.val) ((a₁) i.succ.val) (ψ),?_,?_⟩
  · exact fun i x =>
      ((q.mirrored ((g₁) i.succ.val) ((a₁) i.succ.val) ((h₁) i.succ.val) (ψ)).derivative x).symm
  exact fun i => (q.parity ((g₁) i.succ.val) ((a₁) i.succ.val) ((h₁) i.succ.val) (ψ)).derivative

def slices (i : ℕ) : Balance.Slice (Body (χ.width (N-i)) z.ha (W)) :=
  q.slice ((g₁) i) ((a₁) i) ((h₁) i) (ψ)

def edgeAt (i : ℕ) (hi : i < N) :
    Balance.Edge (q.slices χ N g₀ c i) (q.slices χ N g₀ c (i+1)) R C₁ L :=
  q.move ((g₁) (i+1)) ((a₁) (i+1)) ((h₁) (i+1)) g₀ c
    ((g₁) i) ((a₁) i) ((h₁) i) (Spherical.Projection.Tower.Path.consecutive χ
      (le_refl N) ⟨i,hi⟩) (q.outlet χ N g₀ ⟨i,hi⟩) (multiple χ N (i+1))

theorem edge_zero (i : Fin N) :
    (q.edgeAt χ N g₀ c i.val i.isLt).step.derivative 0 =
      Chamber.transition χ N (q.sequence χ N g₀ c) i :=
  q.moved ((g₁) i.succ.val) ((a₁) i.succ.val) ((h₁) i.succ.val) g₀ c
    ((g₁) i.val) ((a₁) i.val) ((h₁) i.val)
    (Spherical.Projection.Tower.Path.consecutive χ (le_refl N) i)
    (q.outlet χ N g₀ i) (multiple χ N i.succ.val)

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
