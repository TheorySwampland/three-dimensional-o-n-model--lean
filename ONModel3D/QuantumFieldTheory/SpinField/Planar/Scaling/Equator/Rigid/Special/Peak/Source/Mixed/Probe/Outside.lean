module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pack every separated word inside one wall and retain the exterior
functional. The bound for the tensor at infinity sees the whole input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Peak.Wall (terminal tendsto_terminal)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Selection.Network.Eliminate.Origin.Cap.Traction renaming scaled → scaledTemplate
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

open Selection.Network.Mobius.Table (monic sample sample_add sample_smul sample_zero sample_push
  place Clean clean_induction word)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {n : ℕ} {y : Point 2} {z : Config 2 m} {p : ℕ → Fin m → Site}
    {ξ τ : ℕ → Point 2 → Site} {U : Set (Point 2)} {Δ : ℝ}

open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Network.Eliminate.Origin.Cap

variable {r : ℝ}

open Traction (Input Carrier View Mark tensorAt beyond)
open Thermal.Exclusion.Detection.Mixing.Purify (constant constant_price bounded_constant)

variable (K : Column g) (v : Fin m → Symbol)
    {Λ : Selection.Network.Mobius.Table →ₗ[ℝ] ℝ}

structure Outside (K : Column g) (X : ℕ → Observable) (v : Fin m → Symbol)
    (p : ℕ → Fin m → Site) (r : ℝ) (Λ : Selection.Network.Mobius.Table →ₗ[ℝ] ℝ) : Prop where
  view : View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ r Λ
  read : ∀ T ∈ Clean (beyond r), Tendsto (observe g X v p g.cell T) u (𝓝 (Λ T))
  far : Traction.Flux.Decays (tensorAt Λ K.Δ K.table (Fin.elim0 : Fin 0 → Mark) 0)

theorem outside (hP : g.Q ∈ primaryLaws ν g.F g.p) (hx : Scalar u t X)
    (hp : approaches u t p z) (hz : Function.Injective z)
    (hr : 0 < r) (h : ∀ i, ‖z i‖ < r) : ∃ Λ, Outside K X v p r Λ := by
  classical
  let l := sampling g hr
  let L := pack ν t X v p
  obtain ⟨A,hA,hx'⟩ := pack_price v hν g.tends hx hp hz hr h
  let good (k : ℕ) := IsBoundedObservable (L k) ∧ DependsOn (L k) (box (l.radius k) : Set Site) ∧
    prediction (L k) (l.radius k) ≤ A
  let Y (k : ℕ) := if good k then L k else constant 0
  have hY : Input l Y A := by
    refine ⟨.of_forall fun k => ?_,.of_forall fun k => ?_,?_⟩
    · unfold Y
      split
      · exact (show good k by assumption).1
      · exact bounded_constant _
    · unfold Y
      split
      · exact (show good k by assumption).2.1
      · exact fun _ _ _ => rfl
    filter_upwards [l.positive hr] with k hk
    unfold Y
    split
    · exact (show good k by assumption).2.2
    exact (constant_price hk 0).trans (abs_zero.trans_le hA.le)
  obtain ⟨B,F,hF⟩ := Traction.exists_carrier hν g.raw g.probe g.cluster hr hA.le hY g.large
  have hf := primary_fixed hν g.raw g.probe hP
  have hd := (Equator.Law.dimension_coarse hν g.raw g.probe hf).1
  rw [Equator.Law.dimension_eq hν g.raw g.probe g.cluster K.scales] at hd
  have hv : View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ r F :=
    ⟨g.raw,g.probe,hf.2,g.cluster,K.scales,by linarith only [hd],hr,K.stress,K.templates,
      ⟨fun _ _ => ⟨B,hF.size,fun ha _ => hF.bound ha⟩⟩⟩
  refine ⟨F,hv,fun T hT => (hF.limit T hT).congr' ?_,hv.far_unmarked hF g.large hY _ _⟩
  filter_upwards [hx'] with k hk
  unfold Traction.sampled
  rw [show Y k = L k from ite_eq_left (show good k from hk)]
  exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
