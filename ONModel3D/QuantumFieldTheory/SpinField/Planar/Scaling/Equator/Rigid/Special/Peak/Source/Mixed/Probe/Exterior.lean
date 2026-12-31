module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Place

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Probe.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Group
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Identify the exterior stress response, with or without other marks,
from the limit of clean tables at fixed positive separations. -/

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

open Traction (Free₀ array array_cons fine_diagonal seed_price exists_apart seed)
open Selection.Network.Mobius.Table (sample_mul push_X)

variable {K v} (h : Outside K X v p r Λ)

include h

theorem Outside.lattice {w : Config 2 n} (hw : Free₀ r w) (η : Fin n → Mark) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Tendsto (observe g X v p g.cell
      (array K.Δ K.table (fun _ => e) η w)) u
        (𝓝 (Λ (array K.Δ K.table (fun _ => e) η w))) := by
  obtain ⟨ρ,hρ,hs,hf⟩ := exists_apart hw.1 hw.2
  obtain ⟨_,_,ha⟩ := seed_price g.raw g.probe g.cluster K.templates hρ
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with e he
  have hap : Traction.Apart r w (fun _ => ρ) (fun k => seed K.Δ K.table e (η k)) :=
    ⟨fun _ => hρ,fun k => (ha e he.1 (by linarith only [he.2]) (η k)).1,hs,hf⟩
  exact h.read _ hap.member

theorem Outside.joint {w : Config 2 n} (hw : Free₀ r w) (η : Fin n → Mark) :
    Tendsto (fun k => observe g X v p g.cell
      (array K.Δ K.table (fun _ => size k) η w) (step k)) (filter u)
        (𝓝 (Traction.mean Λ K.Δ K.table η w)) :=
  limit (f := fun e => observe g X v p g.cell
    (array K.Δ K.table (fun _ => e) η w)) (h.lattice hw η)
      ((h.view.limit η hw).comp fine_diagonal)

theorem Outside.exterior (A : Table u ν t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (hp : approaches u t p z) (hz : Function.Injective (Fin.cons y z))
    (hy : y ∈ beyond r) :
    field K hx v z y = tensorAt Λ K.Δ K.table (Fin.elim0 : Fin 0 → Mark) 0 y := by
  ext i j
  have hw : Free₀ r (Fin.cons y (0 : Config 2 0)) := by
    refine ⟨fun i j _ => by omega,?_⟩
    intro a
    cases a using Fin.cases with
    | zero => exact hy
    | succ a => exact Fin.elim0 a
  refine tendsto_nhds_unique (placed_limit K hx v A hP hp hz i j)
    ((h.joint hw (Fin.cons (.inr (i,j)) Fin.elim0)).congr fun k => ?_)
  simp only [array, Fin.prod_univ_succ,Fin.cons_zero,seed,Finset.univ_eq_empty,
    Finset.prod_empty,mul_one]

theorem Outside.mean (A : Table u ν t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hp : approaches u t p z) (l : Fin n → Fin 2) {w : Config 2 n}
    (hi : Function.Injective (Fin.append w z)) (hw : Free₀ r w) :
    A.H _ (Fin.append (some ∘ l) v) (Fin.append w z) =
      Traction.mean Λ K.Δ K.table (Sum.inl ∘ l) w := by
  have hf : approaches u t (fun i => g.cell i ∘ w) w :=
    tendsto_pi_nhds.mpr fun i => cell_limit g _
  refine tendsto_nhds_unique ((monic_limit g A v hP K.scales hp l w hi hf).comp step_limit)
    ((h.joint hw (Sum.inl ∘ l)).congr fun k => ?_)
  simp only [array,monic,Function.comp_apply,seed,place,push_X,map_one,one_mul,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
