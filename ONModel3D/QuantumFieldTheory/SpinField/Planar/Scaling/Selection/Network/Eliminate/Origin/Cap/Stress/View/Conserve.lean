module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Conserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Follow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Continuity in the position of one table beside a fixed product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ}

variable {hν : IsFreeBoundaryState betaChi ν} (S : View hν F p s T W κ M δ R₀ Λ)

include S

/-- A moving table beside fixed ones. -/
theorem View.place_continuousAt {P G : Table} {A B : Set (Point 2)} {y : Point 2} (hP : P ∈ Clean A)
    (hG : G ∈ Clean B) (hd : Disjoint ((fun x => x + y) '' A) B) (hA : (fun x => x + y) '' A ⊆ beyond R₀)
    (hB : B ⊆ beyond R₀) : ContinuousAt (fun z => Λ (place z P * G)) y := by
  have h₁ : Converges (𝓝 y) (fun z => place z P) (place y P) ((fun x => x + y) '' A) := by
    refine (Converges.const (l := 𝓝 y) hP).push (f := fun z x => x + z) (u := fun _ _ => 1) (u₀ := fun _ => 1)
      (fun x₀ _ x hx => ⟨hx.add tendsto_id,tendsto_const_nhds⟩) (add_left_injective y).injOn
  have h₂ := h₁.mul (Converges.const (l := 𝓝 y) hG) hd
  exact S.observer.tendsto S.raw S.probe S.fixed S.cluster S.scales s S.dimension h₂ (Set.union_subset hA hB)

/-- The table of several small marks and its points. -/
theorem View.array_clean {μ : Fin n → Mark} {x : Config 2 n} {ρ : ℝ} {e : Fin n → ℝ}
    (hsep : ∀ i j, i ≠ j → 10*(ρ+ρ) < dist (x i) (x j)) (hρ : 0 < ρ) (he : ∀ k, 0 < e k ∧ 2*e k < ρ) :
    array Δ W e μ x ∈ Clean (⋃ k, ball (x k) ρ) := by
  obtain ⟨A,_,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  refine clean_prod (fun k => clean_mono ?_ (clean_place (x k) (hseed (e k) (he k).1 (he k).2 (μ k)).1)) fun i j hij => ?_
  · rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hz
  · exact ball_disjoint_ball (by linarith only [hsep i j hij,hρ])

/-- One more mark moves continuously. -/
theorem View.head_continuousAt {μ : Fin n → Mark} {x : Config 2 n} {ρ : ℝ} {y : Point 2} {j : Mark} {e : ℝ}
    {e' : Fin n → ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j : Fin (n+1), i ≠ j → 10*(ρ+ρ) < dist ((Fin.cons y x : Config 2 (n+1)) i) ((Fin.cons y x : Config 2 (n+1)) j))
    (hfar : ∀ i, 10*(R₀+ρ) < ‖(Fin.cons y x : Config 2 (n+1)) i‖) (he : 0 < e ∧ 2*e < ρ)
    (he' : ∀ k, 0 < e' k ∧ 2*e' k < ρ) :
    ContinuousAt (fun z => Λ (array Δ W (Fin.cons e e') (Fin.cons j μ) (Fin.cons z x))) y := by
  obtain ⟨A,_,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  have hs₁ (k : Fin n) : 10*(ρ+ρ) < dist y (x k) := hsep 0 k.succ (Fin.succ_ne_zero k).symm
  have hs₂ (i j : Fin n) (hij : i ≠ j) : 10*(ρ+ρ) < dist (x i) (x j) :=
    hsep i.succ j.succ fun h => hij (Fin.succ_injective _ h)
  have hball (z : Point 2) (hz : 10*(R₀+ρ) < ‖z‖) : ball z ρ ⊆ beyond R₀ := by
    intro w hw
    have h₁ : ‖z‖ ≤ ‖w‖ + dist w z := by
      rw [dist_eq_norm]
      calc
        ‖z‖ = ‖w - (w - z)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    rw [mem_ball] at hw
    change 10*R₀ < ‖w‖
    linarith only [h₁,hw,hz,hρ]
  have himage : (fun w => w + y) '' ball (0 : Point 2) ρ ⊆ ball y ρ := by
    rintro _ ⟨w,hw,rfl⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hw
  have h := S.place_continuousAt (y := y) (hseed e he.1 he.2 j).1 (S.array_clean (μ := μ) hs₂ hρ he')
    ((Set.disjoint_iUnion_right.mpr fun k => ball_disjoint_ball (by linarith only [hs₁ k,hρ])).mono_left himage)
    (himage.trans (hball y (hfar 0))) (Set.iUnion_subset fun k => hball (x k) (hfar k.succ))
  exact h.congr (.of_forall fun z => congrArg Λ (array_cons e e' j μ z x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
