module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Expand

/-!
# Scheduled and fixed-width lattice readings at a mirror

A fixed-width stress at the origin expands into two magnetic labels.
The other stress is kept at its scheduled width. The pair of new
magnetic sites and the spectator use the original common lattice.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction TopologicalSpace
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule width physical Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ}
    {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {u t : ℝ} {q : Fin 3 × Fin 3}

open Insertion.Radial (Index color)
open Shell.Visitor (sites points labels)
open Construction.ContactGrid (spinWord)

namespace Realize.Near

def lattice (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (k : ℕ) (r : ℕ+) (l : Fin m → Letter) (x : Fin m → Site) : ℝ :=
  Transfer.productWord ν (slot z Δ B k r ∘ l) x

def observed (z : Spacing → Spacing) (Δ B : ℝ) (k : ℕ) (r : ℕ+)
    (q : Fin 3 × Fin 3) : Observable :=
  physical Δ B z (mesh k) r (Insertion.pair q)

def opened (q : Fin 3 × Fin 3) (i : Index) : Fin 3 → Letter :=
  Fin.cons (.inl (color i)) (Fin.cons (.inl (color i)) ![.inr q])

def double (q : Fin 3 × Fin 3) : Fin 2 → Letter :=
  ![.inr q, .inr q]

theorem known_tendsto (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hj : PointSource.Joint ν Y H)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (hk : Known H σ τ (Multiple.kernel ν z Δ B))
    (l : Fin m → Letter) {y : Config 2 m} {x : ℕ → Fin m → Site}
    (hy : Function.Injective y) (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j)
      atTop (𝓝 y)) :
    Tendsto (fun j => lattice ν z Δ B (n j) (R j) l (x j)) atTop
      (𝓝 (Multiple.kernel ν z Δ B m (Sum.map id Insertion.pair ∘ l) y)) := by
  rw [← hk l hy]
  refine (hj.tendsto (Sum.elim σ τ ∘ l) (x := x) hy hx).congr fun j => ?_
  unfold PointSource.reading lattice
  apply congrArg (fun Z : Fin m → Observable => Transfer.productWord ν Z (x j))
  funext i
  simp only [Function.comp_apply]
  cases l i with
  | inl a => exact congrFun (hσ a) j
  | inr s => exact congrFun (hτ s) j

theorem observed_bound (z : Spacing → Spacing) (Δ B : ℝ) (k : ℕ) (r : ℕ+)
    (q : Fin 3 × Fin 3) : IsBoundedObservable (observed z Δ B k r q) :=
  IsBoundedObservable.of_continuous (Shell.Visitor.physical_continuous ..)

theorem two (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (k : ℕ) (r : ℕ+) (q : Fin 3 × Fin 3) (v : Site) :
    mixed ν (observed z Δ B k r q) (observed z Δ B k r q) 0 v =
      lattice ν z Δ B k r (double q) ![0, v] := by
  simp only [mixed, observed, lattice, Transfer.productWord, Fin.prod_univ_two, double,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, slot]
  rfl

theorem one (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (k : ℕ) (r w : ℕ+) (q : Fin 3 × Fin 3) (v : Site) :
    mixed ν (observed z Δ B k r q) (observed z Δ B k w q) 0 v =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (spread (mesh k) r).val)
        (Insertion.pair q) i *
        lattice ν z Δ B k w (opened q i) (sites r (0, ![v]) i) := by
  let F : Observable := fun ξ => observed z Δ B k w q
    (QFTInfra.LatticeMaximalCorrelation.translate v ξ)
  have hf : IsBoundedObservable F := (observed_bound z Δ B k w q).translate v
  refine Eq.trans ?_ ((Compact.physical_pairing ν z Δ B (mesh k) r (Insertion.pair q)
    ![] 0 ![] hf).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [F, observed, spinWord, Fin.prod_univ_zero, mul_one]
    rw [mul_comm]
    rfl
  refine Finset.sum_congr rfl fun i _ => congrArg
    (Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (spread (mesh k) r).val)
      (Insertion.pair q) i * ·) ?_
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [F, observed, spinWord, labels, sites, opened, Fin.prod_univ_succ,
    Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, slot,
    Function.comp_apply, QFTInfra.LatticeMaximalCorrelation.translate, add_zero]
  ring

def pole (u : ℝ) : Point 2 := (2*u) • axis (d := 2) 2

def site (u : ℝ) (k : ℕ) : Site := twice ⌊u * k⌋₊

theorem pole_ne (hu : 0 < u) : pole u ≠ 0 := by
  intro h
  have hz := congrFun h 2
  simp [pole,axis,hu.ne'] at hz

theorem separated (hu : 0 < u) : Function.Injective (![0,pole u] : Config 2 2) := by
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (pole_ne hu he.symm).elim
  · exact (pole_ne hu he).elim
  · rfl

theorem site_limit (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    Tendsto (fun j => position (mesh (n j)) ∘ ![0, site u (n j)]) atTop
      (𝓝 (![0,pole u] : Config 2 2)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · change Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0)
    exact tendsto_const_nhds.congr fun _ => by funext i; simp [position]
  · exact twice_limit hn hu

theorem locate_limit (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    Tendsto (fun j => Shell.Visitor.locate (mesh (n j)) (0, ![site u (n j)])) atTop
      (𝓝 ((0,![pole u]) : Point 2 × Config 2 1)) := by
  have hz : Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun _ => by funext i; simp [position]
  have hv : Tendsto (fun j => position (mesh (n j)) ∘ ![site u (n j)]) atTop
      (𝓝 (![pole u] : Config 2 1)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    exact twice_limit hn hu
  exact hz.prodMk_nhds hv

end Realize.Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
