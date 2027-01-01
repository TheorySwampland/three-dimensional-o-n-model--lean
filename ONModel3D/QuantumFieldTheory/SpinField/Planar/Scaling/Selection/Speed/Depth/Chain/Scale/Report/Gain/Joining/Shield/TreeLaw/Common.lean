module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Prior

/-! The raw input moment of the concrete trial is the moment of its
coarse rows. Thus the original and the earlier pixel limits suffice
for every common marginal, restored or calibrated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw


open Filter
open Physical.Window (region shortRows Available)
open Experiment (Pixels)
open Experiment.Layout (forest)
open Recovery.Layer.Band.Tree (child)
open scoped Topology

variable {T : Translation.Tilt (Word B m)} {τ D₀ : ℝ}
    (p : ℕ → Pixels B) (σ : SpinConfiguration 2) (h : T.Disk δ D₀)
    (ht : |τ| < δ) (R N : ℕ) (depth : ℕ → ℕ) (H : Word B m → Law B) (K : Rules B m)

local notation "L₀" => charts T R N
local notation "Λ" => areas p R depth T
local notation "rows₀" => privateRows p σ h ht R N depth
local notation "a₀" => samples p σ h ht R N depth


open Critical
open Equator.Rigid (normalizedLaw)
open Experiment.Reading (InnerLimit regroup)
open Physical.Window (Projects)

variable {j : ℕ} {Q : FieldLaw 2} {U₀ : Reference.Sensor (Field 2) B}

def topRule (H : Word B m → Law B) (K : Rules B m) : ℕ × Site → Word B m → Law B
  | (0,_) => H
  | (i+1,z) => K i z

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem sensor_input (a : Experiment.Sample B m) (x : ↥a.layout.leaf → Word B m) :
    moment ν (a.raw H K) x = a.moment ν H a.layout.leaf x := by
  refine integral_congr_ae (.of_forall fun ω => ?_)
  refine prod_congr rfl fun z _ => ?_
  rw [Experiment.Rows.start,dite_eq_left z.property]
  rfl

omit [MeasurableSingletonClass B] in
theorem coarse_rows {P₀ : (↥(L₀).leaf → Word B m) → ℝ}
    (h₀ : ∀ x, Tendsto (fun i => (a₀ i).moment ν H (L₀).leaf x) atTop (𝓝 (P₀ x))) :
    Converges ν H atTop L₀ Λ (fun i => (a₀ i).raw H K) P₀ (fun z => topRule H K z.val) := by
  refine ⟨fun x => (h₀ x).congr' (.of_forall fun i => (sensor_input H K (a₀ i) x).symm),?_⟩
  rintro ⟨⟨_|j,z⟩,hz⟩ x y <;> exact tendsto_const_nhds

theorem common_marginal (t : Balance.Track B ρ J b G)
    (hd : Tendsto depth atTop atTop)
    (hp : InnerLimit ν Q a₀ ρ.kernel U₀ ((L₀).grow (j+1)).leaf j)
    (h₀ : ∀ x, Tendsto (fun i => (a₀ i).moment ν ρ.kernel (L₀).leaf x)
      atTop (𝓝 (entries T.base (L₀).leaf x))) :
    Marginal L₀ j ρ.kernel
      (entries ((regroup U₀ m).draw (normalizedLaw Q)) ((L₀).grow (j+1)).leaf)
      (fun z => mixed ρ.kernel K j z.val)
      (entries T.base (L₀).leaf) (fun z => topRule ρ.kernel K z.val) := by
  refine coarse t Experiment.Layout.forest_separate (hd.eventually (eventually_gt_atTop j))
    (.of_forall fun i => ?_) (.of_forall (unpriced p σ h ht R N depth K ρ))
    (observed p σ h ht R N depth ρ.kernel K hd hp)
    (coarse_rows p σ h ht R N depth ρ.kernel K h₀)
  exact ⟨((a₀ i).restart ρ.kernel K).copies,((a₀ i).restart ρ.kernel K).agrees⟩

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
