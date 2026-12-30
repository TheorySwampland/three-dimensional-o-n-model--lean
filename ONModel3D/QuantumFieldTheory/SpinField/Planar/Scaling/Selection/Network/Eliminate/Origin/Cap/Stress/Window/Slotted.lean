module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Insert

/-! An extra stress slot acts on the compact magnetic window by a symmetric
traceless tensor. Extend the tensor by zero wherever the support meets the
excluded set. Only the regular positions enter the insertion rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Thermal.Exclusion.Delete.Exterior hiding position
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready)
open Planar.Stress.Multiple.Expansion.Window (Block)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)

variable {u : Slots} {B M κ δ ρ t e : ℝ} {b : Block}
    {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table}

open Thermal.Exclusion.Delete.Exterior.Shell (Entry region)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (chart)
open Planar.Stress (Tensor)

variable {ι : Type} [Fintype ι] {D : Planar.Stress.Multiple.Expansion.Window.Table ι}
    {y : Point 2}

private def regular (D : Planar.Stress.Multiple.Expansion.Window.Table ι)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (y : Point 2) : Prop :=
  ∀ j, ∀ x ∈ tsupport (weight (D.term j)), clear R u ρ t (D.term j) (y,x)

private def response (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (D : Planar.Stress.Multiple.Expansion.Window.Table ι)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (y : Point 2) : Tensor :=
  Matrix.of fun a d => ∑ j, D.coeff j * entry Λ Δ W R u ρ t (D.term j) y a d

private theorem response_stress (S : Scene hν s T W κ M δ m X U K Λ)
    (hD : D.compact) (hy : regular D R u ρ t y) :
    (response Λ Δ W D R u ρ t y).IsSymm ∧ (response Λ Δ W D R u ρ t y).trace = 0 := by
  constructor
  · ext a d
    simp only [Matrix.transpose_apply, response, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg (D.coeff j * ·) ?_
    exact congrFun (congrFun (entry_symmetric S (hy j)) a) d
  · change (∑ a, ∑ j, D.coeff j * entry Λ Δ W R u ρ t (D.term j) y a a) = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (entry_trace S (hD j) (hy j))

private theorem response_continuous (S : Scene hν s T W κ M δ m X U K Λ)
    (hD : D.compact) (hy : regular D R u ρ t y) :
    ContinuousAt (response Λ Δ W D R u ρ t) y := by
  refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun d => ?_
  exact tendsto_finsetSum _ fun j _ => Tendsto.const_mul (D.coeff j)
    (continuousAt_pi.mp (continuousAt_pi.mp (entry_continuous S (hD j) (hy j)) a) d)

private theorem reading_cons (Λ : Table →ₗ[ℝ] ℝ) (Δ : ℝ) (W : Fin 3 → Fin 3 → Table)
    (D : Planar.Stress.Multiple.Expansion.Window.Table ι)
    (R : ℝ) (u : Slots) (ρ t : ℝ) (y : Point 2) (a : Entry) :
    reading Λ Δ W D R ((y,a)::u) ρ t =
      response Λ Δ W D R u ρ t (chart ρ t y) a.1 a.2 := by
  refine Finset.sum_congr rfl fun j _ => congrArg (D.coeff j * ·) ?_
  rw [entry_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change weight (D.term j) x * (R^3)^((y,a)::u).length *
      mean Λ Δ W (marks ((y,a)::u) (D.term j)) (config R ((y,a)::u) ρ t x) = _
  rw [mean_cons]
  simp only [List.length_cons, pow_succ, mul_assoc]

theorem slotted (S : Scene hν s T W κ M δ m X U K Λ)
    (hρ : 8192 < ρ) (hr : Ready ρ t) (hu : Valid u) (hD : D.compact) (hd : Separate D)
    (hout : ∀ j k y, y ∈ tsupport ⇑((D.term j).f k) → ρ*R/2 < radius y)
    {G : Slots → ℝ → ℝ} (hg : ∀ w, G w t = reading Λ Δ W D R w ρ t) :
    ∃ H, Cap.Flow.Slotted G u ρ t H ∧
      ∀ y, (∀ j x, x ∈ tsupport (weight (D.term j)) →
        Free₀ R (Fin.cons (R • y) (config R u ρ t x))) →
        ∀ a d, H y a d = ∑ j, D.coeff j * ∫ x : Config 2 (D.term j).n,
          weight (D.term j) x * (R^3)^u.length *
            (R^3 * tensorAt Λ Δ W (marks u (D.term j)) (config R u ρ t x) (R • y) a d) := by
  classical
  let H (y) := if regular D R u ρ t y then response Λ Δ W D R u ρ t y else 0
  have hreg (x : Point 2) (hx : x ∈ region (Point 2)) (hn : x ∉ Packing.sites u) :
      regular D R u ρ t (chart ρ t x) := by
    intro j z hz
    exact chart_free S.size hr hu hx hn (separate_free hd hD j S.size hρ (hout j) z hz)
  have he {y} (hy : regular D R u ρ t y) : H y = response Λ Δ W D R u ρ t y := ite_eq_left hy
  refine ⟨H,⟨?_,?_,?_⟩,?_⟩
  · intro y
    by_cases hy : regular D R u ρ t y
    · rw [he hy]
      exact response_stress S hD hy
    · simp [H,hy,Matrix.IsSymm]
  · intro x hx hn a
    rw [hg, he (hreg x hx hn)]
    exact reading_cons _ _ _ _ _ _ _ _ _ _
  · intro x hx hn
    have hy := hreg x hx hn
    refine (response_continuous S hD hy).congr_of_eventuallyEq ?_
    exact (eventually_all.mpr (fun j => clear_nearby (hD j) (hy j))).mono fun _ hz => he hz
  · intro y hy a d
    rw [he hy]
    exact Finset.sum_congr rfl fun j _ => congrArg (D.coeff j * ·) (entry_eq _ _ _ _ _ _ _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
