module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Pole

/-! The centered pair costs at most the product of the two
original wall prices. The Gibbs prediction is taken separately at
each source before cutting the two disjoint fourfold boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)
open MeasureTheory StatisticalMechanics PhaseDiagram
open Wall (Observable vacuum)
open Positive.Cross (wave)
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Positive.Opposite (reverse)
open Positive.Transfer (plane)
open Stiffness.Markov (given lower integral_mirror_sq)
open CenterPlane (measurable_observed)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open Critical (mem_box_norm)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Shell.Arm (move_subset)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open Stress.Fixed.Gap.Infinity (product_price)

variable {p r : ℕ} {X : Observable}

def pair (X : Observable) : Fin 2 → Observable := ![reverse X,X]

theorem pair_box (hx : DependsOn X (box r : Set Site)) (i : Fin 2) :
    DependsOn (pair X i) (box r : Set Site) := by
  fin_cases i
  · exact reverse_box hx
  · exact hx

theorem shifted (p : ℕ) (X : Observable) (σ) :
    recenter p X σ = X (moveSpin (-height p) σ) := by
  apply congrArg X
  funext x
  change σ ((Positive.Transfer.move p).symm x) = σ (-height p + x)
  simp [Positive.Transfer.move,height]

theorem upper (p : ℕ) (X : Observable) (σ) :
    reverse (recenter p X) σ = reverse X (moveSpin (height p) σ) := by
  change recenter p X (σ ∘ axisReflection 2 (2*0)) =
    X (moveSpin (height p) σ ∘ axisReflection 2 (2*0))
  rw [shifted]
  apply congrArg X
  funext x
  change σ (axisReflection 2 _ (-height p + x)) = σ (height p + axisReflection 2 _ x)
  apply congrArg σ
  funext k
  by_cases hk : k = 2
  · subst k
    simp [axisReflection,height,add_comm]
  · simp [axisReflection,height,hk]

theorem twin_eq (p : ℕ) (X : Observable) :
    ⇑(twin p X) = boxWord (poles p) (fun i => ⇑(pair X i)) := by
  funext σ
  rw [boxWord,Fin.prod_univ_two]
  exact congrArg₂ (· * ·) (upper p X σ) (shifted p X σ)

theorem twin_box (hx : DependsOn X (box r : Set Site)) (hp : r ≤ p) :
    DependsOn (twin p X) (box (4*p) : Set Site) := by
  rw [twin_eq]
  intro σ τ he
  refine Finset.prod_congr rfl fun i _ => pair_box hx i fun x hu => he (poles p i + x) ?_
  exact move_subset (poles_mem p i) (by omega : p + r ≤ 4*p)
    (Finset.mem_map.mpr ⟨x,hu,rfl⟩)

theorem twin_price (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ r ≥ 2, ∀ p ≥ 16*r, ∀ X : Observable,
      DependsOn X (box r : Set Site) →
      prediction (twin p X) (4*p) ≤ C^2 * prediction X r ^ 2 := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  refine ⟨C,hC,fun r hr p hp X hx => ?_⟩
  rw [twin_eq]
  have hh := product_price (poles_separate (by omega) hp)
    (fun _ => by omega) (by omega : 0 < 4*p) (poles_cover hp) hC (fun _ => hc _ hr)
    (fun i => IsBoundedObservable.of_continuous (pair X i).continuous) (pair_box hx)
  rw [Fin.prod_univ_two] at hh
  change _ ≤ C^2 * (prediction (reverse X) r * prediction X r) at hh
  rwa [reverse_price,← sq] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
