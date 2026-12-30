module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cubic remainder estimate for a small displacement of the first
mark. The number, type and positions of the other marks are fixed. -/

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

variable {R d : ℝ} {z : Config 2 n} {x : Point 2}

/-- The reading with one leading mark. -/
def lone (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table) (η : Fin n → Mark)
    (z : Config 2 n) (μ : Mark) (x : Point 2) : ℝ :=
  mean Λ Δ W (Fin.cons μ η) (Fin.cons x z)

theorem Scene.view_mark (S : Scene hν s T W κ M δ m X U K Λ) (h : Clearing R₀ x z R)
    (hd : 0 < d) (hd' : 2*d < R) (η : Fin n → Mark) (μ : Mark) {v : Point 2} (hv : dist v base ≤ reach) :
    Tendsto (fun a => view Λ Δ W η z x d a (stretch Δ d (place v (seed Δ W a μ)))) (𝓝[>] 0)
      (𝓝 (d^(markEnergy Δ μ)*lone Λ Δ W η z μ (frameMap x d v))) := by
  have hf := h.free (frameMap_close _ hd hd' (reach_near hv))
  have hl := (S.limit (Fin.cons μ η) hf).comp (fine_cons (scale_fine hd) fine_diagonal)
  refine (hl.const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (view_single η z x v hd ha μ).symm

theorem frameMap_base (x : Point 2) (d : ℝ) : frameMap x d base = x := by
  rw [frameMap,sub_self,smul_zero,add_zero]

theorem frameMap_step (x : Point 2) (d u : ℝ) (j : Fin 3) :
    frameMap x d (base + u • axis j) = x + (d*u) • axis j := by
  rw [frameMap,add_sub_cancel_left,smul_smul]

theorem Scene.shift_bound (S : Scene hν s T W κ M δ m X U K Λ) (h : Clearing R₀ x z R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → 2*d < R → d ≤ 1 →
      ∀ (η : Fin n → Mark) (μ : Mark) (j : Fin 3) (u : ℝ), |u| ≤ reach →
        |lone Λ Δ W η z μ (x + (d*u) • axis j) - lone Λ Δ W η z μ x -
          effect Λ Δ W η z x d (straight j u) (pull j u) μ| ≤ C*d^3 := by
  obtain ⟨A,r,hA,hr,hc⟩ := S.increment_calm
  obtain ⟨B,hB,hg⟩ := straight_guided
  obtain ⟨C,hC,hb⟩ := S.defect_bound h hA hB
  refine ⟨C,hC,fun {d} hd hd' h₁ η μ j u hu => hb hd hd' h₁ (hg j u hu) η μ
    (D := fun e => increment j u (seed Δ W e μ)) ?_ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT (half_pos small_pos)] with e he he'
    exact ⟨hc _ he.1 he.2.le μ j u hu,S.reproduces_straight he.1 (by linarith only [he'.2]) μ j hu⟩
  · have hu' := straight_near j hu (t := 1) ⟨zero_le_one,le_rfl⟩
    rw [straight,one_mul] at hu'
    have h₂ := (S.view_mark h hd hd' η μ hu').sub (S.view_mark h hd hd' η μ
      (show dist base base ≤ reach by rw [dist_self]; exact reach_pos.le))
    rw [frameMap_step,frameMap_base,← mul_sub] at h₂
    simpa only [increment,map_sub] using h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
