module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split

/-!
# Three axial two point limits

One or both copies of the measured stress are opened at a fixed physical
width. Take the mesh limit first in each term. The width limit then
recovers the same stress two point function.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

namespace Realize.Near

open Insertion.Radial (Index)
open Shell.Visitor (sites points)

/-- A prescribed physical half-width in each face diagonal. -/
def packet (z : Spacing → Spacing) (Δ B : ℝ) (k : ℕ) (t : ℝ)
    (q : Fin 3 × Fin 3) : Observable :=
  observed z Δ B k (width t (mesh k)) q

def standard (G : ScalarStressKernel 2 (Fin 2)) (u : ℝ) (q : Fin 3 × Fin 3) : ℝ :=
  G 2 (Sum.map id Insertion.pair ∘ double q) ![0,pole u]

def cross (G : ScalarStressKernel 2 (Fin 2)) (Δ B u : ℝ) (q : Fin 3 × Fin 3)
    (t : ℝ) : ℝ :=
  splitStress G Δ B (Real.sqrt 2 * t) (Insertion.pair q) 0 ![.inr (Insertion.pair q)] ![pole u]

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hm : Matched ν z Δ B n R)

include hν hS h ht hn hs hm in
theorem scheduled_limit (hu : 0 < u) (q : Fin 3 × Fin 3) :
    Tendsto (fun j => mixed ν (observed z Δ B (n j) (R j) q)
      (observed z Δ B (n j) (R j) q) 0 (site u (n j))) atTop
      (𝓝 (standard (Multiple.kernel ν z Δ B) u q)) := by
  simp only [two]
  exact hm.moving hν hS h ht hn hs (double q) (x := fun j => ![0,site u (n j)])
    (separated hu) (site_limit hn hu)

include hν hS h hn in
theorem packet_limit (B : ℝ) (hu : 0 < u) (q : Fin 3 × Fin 3) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (fun j =>
      mixed ν (packet z Δ B (n j) t q) (packet z Δ B (n j) t q) 0 (site u (n j))) atTop
      (𝓝 (standard (Multiple.read ν z Δ B (Real.sqrt 2 * t)) u q)) := by
  let l := Sum.map id Insertion.pair ∘ double q
  have hx : Tendsto (fun j : ℕ => position (integerMesh j) ∘ ![0,site u (j+1)]) atTop
      (𝓝 (![0,pole u] : Config 2 2)) := by
    simpa only [mesh, Nat.add_sub_cancel] using site_limit (n := fun j => j+1)
      (tendsto_add_atTop_nat 1) hu
  have hsmall := UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2)
  filter_upwards [hsmall.eventually (Multiple.lattice_limit hν hS h B 2 l _ (separated hu))]
    with t hL
  refine ((hL (fun j => ![0,site u (j+1)]) hx).comp ((tendsto_sub_atTop_nat 1).comp hn)).congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with j hj
  simp only [Function.comp_apply, Nat.sub_add_cancel hj, Multiple.product, l, double, packet,
    mixed, observed, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.map_inr,
    Multiple.factor, symmetricPart_of_symm (Insertion.pair_symm _),
    mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
  rfl

include hν hS h ht in
theorem packet_width (B : ℝ) (hu : 0 < u) (q : Fin 3 × Fin 3) :
    Tendsto (fun t => standard (Multiple.read ν z Δ B (Real.sqrt 2 * t)) u q)
      (𝓝[>] 0) (𝓝 (standard (Multiple.kernel ν z Δ B) u q)) :=
  (Multiple.width_limit hν hS h ht B 2 (Sum.map id Insertion.pair ∘ double q) _
    (separated hu)).comp (UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2))

include hν hS h ht in
theorem cross_width (B : ℝ) (hu : 0 < u) (q : Fin 3 × Fin 3) :
    Tendsto (cross (Multiple.kernel ν z Δ B) Δ B u q)
      (𝓝[>] 0) (𝓝 (standard (Multiple.kernel ν z Δ B) u q)) := by
  have hi : Function.Injective (Fin.cons (0 : Point 2) ![pole u]) := separated hu
  have he := Multiple.kernel_splitting hν hS h ht B 1 ![.inr (Insertion.pair q)]
    ![pole u] 0 hi _ (Insertion.pair_symm q)
  exact he.comp (UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2))

include hν hS h ht hn hs hm in
theorem cross_limit (hu : 0 < u) (q : Fin 3 × Fin 3) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (fun j => mixed ν (packet z Δ B (n j) t q)
      (observed z Δ B (n j) (R j) q) 0 (site u (n j))) atTop
      (𝓝 (cross (Multiple.kernel ν z Δ B) Δ B u q t)) := by
  have hi : Function.Injective (Fin.cons (0 : Point 2) ![pole u]) := separated hu
  have hsmall := UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2)
  filter_upwards [self_mem_nhdsWithin, hsmall.eventually (Splitting.eventually_injective hi)]
    with t ht' hsep
  have hpos : 0 < t := ht'
  have hw := Shell.Visitor.spread_tendsto (mesh_vanishing.comp hn) hpos
  simp only [packet, one, cross, Multiple.split_formula]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hk := hm.moving hν hS h ht hn hs (opened q i)
    (x := fun j => sites (width t (mesh (n j))) (0, ![site u (n j)]) i)
    (y := points t (0,![pole u]) i) (hsep i.1 i.2.1)
    (Shell.Visitor.tendsto_sites hw (locate_limit hn hu) i)
  have hr := ((hw.const_mul (Real.sqrt 2)).const_mul 2).rpow_const
    (p := 2 * Δ - 3) (Or.inl (by positivity))
  exact (((hr.div_const 2).const_mul (-(3 * Δ) / (8 * Real.pi * B))).mul_const
    (Stress.weight (Insertion.pair q) i.1 i.2.1)).mul hk

end Realize.Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
