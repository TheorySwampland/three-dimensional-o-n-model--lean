module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Clearing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The observation functional for a small frame. Its bound is independent
of the position of the frame and the scales of the other marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {x y : Point 2} {z : Config 2 n} {R : ℝ}

/-- Place the frame at a given centre, beside a fixed table. -/
def focus (Λ : Table →ₗ[ℝ] ℝ) (y : Point 2) (G : Table) : Table →ₗ[ℝ] ℝ where
  toFun Z := Λ (place y Z * G)
  map_add' Y Z := by rw [map_add,add_mul,map_add]
  map_smul' a Z := by rw [map_smul,smul_mul_assoc,map_smul]; rfl

theorem focus_apply (y : Point 2) (G Z : Table) : focus Λ y G Z = Λ (place y Z * G) := rfl

/-- The same observation bound works for every arrangement in a clearing. -/
theorem Scene.focus_bound (S : Scene hν s T W κ M δ m X U K Λ) (h : Clearing R₀ x z R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ closedBall x R, ∀ μ : Fin n → Mark, ∀ e : Fin n → ℝ,
      (∀ i, 0 < e i ∧ 2*e i < R) →
      Sees hν F p Q R B (focus Λ y (array Δ W e μ z)) := by
  obtain ⟨A,hA,ha⟩ := seed_price S.raw S.probe S.cluster S.templates h.pos
  have hK : 0 ≤ K := zero_le_one.trans S.carrier.size
  refine ⟨K^(n+2)*A^n,by positivity,fun y hy μ e he => ⟨by positivity,?_⟩⟩
  intro Z D hZ hD
  let Y : Fin (n+1) → Table := Fin.cons Z (fun k => seed Δ W (e k) (μ k))
  let v := (Fin.cons y z : Config 2 (n+1))
  let P := (Fin.cons D (fun _ : Fin n => A) : Fin (n+1) → ℝ)
  have hc : Apart R₀ v (fun _ => R) Y := by
    refine ⟨fun _ => h.pos,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hZ
      | succ i => exact (ha _ (he i).1 (he i).2 _).1
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact h.away _ hy j
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          rw [dist_comm]
          exact h.away _ hy i
        | succ j => exact h.separate i j fun h => hij (congrArg Fin.succ h)
    · intro i
      cases i using Fin.cases with
      | zero => exact h.far _ hy
      | succ i => exact h.outer i
  have hp : ∀ i, Priced hν F p Q (Y i) R (P i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hD
    | succ i => exact (ha _ (he i).1 (he i).2 _).2
  have hb := S.carrier.bound hc hp
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ] at hb
  have heq : (∏ i : Fin n, P i.succ) = A^n := by simp [P]
  rw [heq] at hb
  refine hb.trans (le_of_eq ?_)
  rw [show P 0 = D from rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
