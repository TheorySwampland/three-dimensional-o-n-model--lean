module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Pool

/-! Pair the exact normalized base table with the pooled, support-labelled seed at any intermediate price. No perturbed inverse is assumed on the initial graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)
    (hw : 32^3*θ.val ≤ j.θ.val)
local notation "U" => low Q Δ p
local notation "σ" => 1/(n:ℝ)

open Coupling (mountedGraph)
open Equator.Rigid (normalizedKernel normalizedLaw)
variable {I Z : Type} (r : Atlas.Resolution) (m : ℕ) (hₛ : s = (128*K)⁻¹)
    (S : Finset (Fin (r.count m))) (e : Patch.Mesh M K (r.width m))
    (b : Mark.Book κ) (D : Module.End ℝ (κ → ℝ)) (hf : Fit F)
local notation "J" => Fin (r.count m)
local notation "Y" => Cell (r.width m)
local notation "a₀" => Atlas.number (r.width m)
local notation "σ₀" => 1/((r.width m):ℝ)
local notation "L₀" => Grade.law (normalizedKernel Q) Δ
local notation "W" => Surface.State I Z M (r.width m)
local notation "G₀" => (fun i : ↥S => mountedGraph j g e (a₀ (Subtype.val i)))
local notation "r₀" => (fun _ (w : Local X.F u) => ((s/j.a.val)^Δ)^(Sigma.fst (Subtype.val w)))
variable (T : Table.Map (Surface.State I Z M (r.width m)))
    (hT : ∀ w : Surface.State I Z M (r.width m), Surface.charge θ w * T w =
      w.2.val.value (Graph.chosen M.guard F.ratio.val w.2.val) b (Grade.law (normalizedKernel Q) Δ) D F)
    (hη : 0 < η.val)
    (x : Cell (r.width m) → low Q Δ p)

def argument (i : J) := (Micro.action sp p j.scale).symm (x (a₀ i))

def portion (y : Activation.Label I Z) : N W :=
  load M (r.width m) y (combine (model ht) (σ₀) ↥S
    (fun i => column ht j g he e (a₀ (Subtype.val i)) hw Δ (x (a₀ (Subtype.val i)))))

include hη hf hT hₛ

theorem initial (y : Activation.Label I Z) :
    N.eval _ (portion ht j g he hw r m S e x y) T =
      N.eval _ (Atlas.Experiment.product (fun i : ↥S => c.injection Δ
        (argument j r m x i.val))) (Atlas.Original.initialTable X r m S sp hη) := by
  obtain ⟨R,hR⟩ := load_test M (r.width m) y T
  rw [portion,hR]
  refine (product (model ht) (σ₀) η (G₀) (r₀) _ _ _ R ?_ ?_).symm
  · intro i V T' ht'
    have h := (columns ht j g he hw).self_of_nhds (r.width m) e (a₀ (Subtype.val i))
    exact h.2 (x (a₀ (Subtype.val i))) V T' ht'
  intro w hp
  let v := pool (fun i : ↥S => mountedGraph j g e (a₀ (Subtype.val i)) (w i))
  have hv : M.Valid Cell.center (σ₀) (univ : Finset Y) v :=
    Coupling.Letter.pooled j r m hₛ g e S w he hp
  have hc : Patch.Cut.OpenAt M Atlas.north v := Coupling.Letter.pooled_clear j r m hₛ g e S w
  have hr : (model ht).price (σ₀) v * R v = v.value Atlas.north b (L₀) D F := by
    have hx := hR ((model ht).raw (σ₀) v)
    rw [load_value ht _ y T hv] at hx
    rw [Model.raw,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at hx
    have h₁ := hT (y,⟨v,hv⟩)
    have h₂ := Seed.north (M := M) (g := v) (n := r.width m) sp b D hf hv e.radius hc
    dsimp only at h₁
    rw [← h₂,← h₁]
    exact hx.symm
  have ho := Atlas.Original.represents X r m S sp hη (L₀) (Grade.law_agrees _ _)
  refine (ho w hp).trans ?_
  refine (Coupling.Letter.joint j r m hₛ g e S w hf b D (normalizedKernel Q) Δ).trans ?_
  exact congrArg (_ * ·) hr.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
