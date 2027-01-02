module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Upload
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Path
import Mathlib.Tactic.Positivity

/-! A signed run of the measured physical steps produces the
verified projected system, with the original initial column and derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter
open scoped Topology Classical
open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower Channel
open Footprint Registration
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] [FiniteDimensional ℝ (low Q Δ Δ)]
    (X : Supply κ Q Δ p d u η)
    (sp : Spectrum Q Δ) (hp : 0 ≤ p)
    {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X kit}
    (j : SeedPair M sp f μ₀) (ev : Coordinate.Even X)
    {n m b : ℕ} {R K H D c C k e σ : ℝ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "Z" => Table.Map X.F.Tone
local notation "d₀" => Coordinate.graph X sp ev
local notation "a₀" => Channel.center X sp ev
local notation "o₀" => Channel.full X sp ev
local notation "a₁" => Channel.minus X sp ev
local notation "f₀" => Measured.positive X sp hp a₀ o₀ j
local notation "f₁" => Measured.magnetic X sp hp a₁ j
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ε α γ : ℝ} {r : Cost k}
    (o : Projection.Section (Mass X.F u) W)
    (h : ε^2 = 1) (A : V →L[ℝ] low Q Δ p)
    (y : Tower.Course (Table.Map X.F.Tone) V W)

local notation "L" => Carrier.Common E

open Pressure.Grid (canvas)
open Pressure.Grid.Orbit (spatial Step)

variable [CompleteSpace W] [CompleteSpace V]
    {a ρ τ μ : ℝ} {ha : 0 ≤ a} {k₀ : ℕ} {B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀ : ℝ}
    {Y : Type} (z : Y → Atlas.Space) (t : Tower.Path b m r.c ρ τ)
    (s : ∀ i : Fin m, Step M (Mass X.F u) (low Q Δ p) (t.n i.succ)
      b ha k₀ c D B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀)
    (g : Arm.Geometry M μ) (he : μ = 4*M.radius)
    (mesh : Patch.Mesh M μ (t.n 0))

local notation "X₀" => Carrier.State W (sheet ε)
local notation "start" => Coupling.start j g he mesh (dimension X.o η v) ha
local notation "P₀" => split o h
local notation "raw" => Coupling.spin (F' := X.F) (u := u)
local notation "sign" => Coupling.spin.toContinuousLinearEquiv.toContinuousLinearMap

omit [FiniteDimensional ℝ (low Q Δ Δ)] in
theorem solve (w : Mode X sp j ev o h A y r K H α γ b n v e)
    (hv : Coupling.Visible j g he (dimension X.o η v))
    (hf : (‖j.sample Δ‖+1) * (2*‖y.q‖) ≤ H)
    (hk : 1+H ≤ k) (hb : 1 < b)
    (hs : ∀ i, Recorded X v n K μ (s i))
    (hm : ∀ i : Fin m, let l := t.n i.succ
      ∀ x, (s i).derivative ((spatial (l*b) ha E).isometry x) =
        (spatial l ha E).isometry ((s i).derivative x))
    (hi : ∀ i : Fin m, let l := t.n i.succ
      ∀ x, each (canvas l ha) sign ((s i).derivative x) =
        (s i).derivative (each (canvas (l*b) ha) sign x))
    (hp₀ : M.exponent + γ ≤ p₀)
    (hex : (b:ℝ)^(M.exponent + γ) * Real.exp (-(1/8*(b:ℝ))) ≤ 1)
    (hD : 2*D*Real.exp δ ≤ r.D)
    (hK : 4*r.C ≤ r.K) (hB : Budget b γ r.c r.κ r.C k r.K μ r.D σ τ ρ)
    (p' : Choice b r.c r.κ) :
    Nonempty (Solution ha t z P₀ A start
      (fun i => transport ha (t.next i) (s i).derivative) y v k H r.K σ e α sign (Coordinate.spin sp p)) := by
  obtain ⟨J,hJ,hx⟩ := upload X sp j ev o h A y g he mesh ha hk w hv hf
  obtain ⟨T,hT⟩ := extend (G := fun l => Pressure.Grid.Body (l*b) ha L →L[ℝ]
    Pressure.Grid.Body l ha L) t hb (fun i => (s i).derivative)
  obtain ⟨⟨P,hP⟩,hw⟩ := realized X sp j ev o h A y J hJ hk t T w
    (fun i => ⟨s i,hT i,hs i⟩) hp₀ hex hD
  obtain ⟨R,hr,hr'⟩ := hw.resolve z hP hK hB p'
  have h₁ : Signed P₀ sign ε := simultaneous o h w.regular
  have h₂ : ∀ x : L, ‖sign x‖ = ‖x‖ := (raw).norm_map
  have h₃ (i : Fin m) (x : Pressure.Grid.Body (t.n i.succ * b) ha L) :
      T (t.n i.succ) ((spatial _ ha E).isometry x) =
        (spatial _ ha E).isometry (T (t.n i.succ) x) := by
    rw [hT]
    exact hm i x
  refine ⟨⟨J,hJ,hk,T,R,hr,hr',reflected ha J hJ hk o h α T t h₃,
    fun _ => rfl,h,h₁,h₂,w.sign,input_bound X sp j ev o h A y w,
    fun _ => inclusion_norm ha J hJ hk P₀ h₁.norm (h₁.contract h₂ h),?_,?_⟩⟩
  · intro x
    rw [hr.initial]
    exact hx x
  intro i x
  rw [hr.transfer,guide ha J hJ hk P₀ α T h₁ h₂ h (t.next i)
    (by rw [hT]; exact hi i)]
  rw [identity_step ha T (t.next i) _ (hT i)]
  rfl

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
