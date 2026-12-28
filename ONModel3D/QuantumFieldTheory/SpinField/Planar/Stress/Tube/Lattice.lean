module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Cover
import ONModel3D.StatisticalMechanics.Stiffness.Plane.Volume

/-! The zero couplings of edges leaving the ambient volume allow us to
compare every intermediate graph with the full internal-bond graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

open Angle
open XY.Current (internalBonds mem_internal)
open LayerBridge.Capacity (exchange)
open NonGaussian.Threshold (betaChi_pos)

variable {Ω S U : Finset Site} {D E : Finset LatticeBond} {β C : ℝ}

theorem coupling_nonneg (hβ : 0 ≤ β) (Ω : Finset Site) (D : Finset LatticeBond) :
    0 ≤ coupling β Ω D :=
  fun _ => ite_nonneg hβ le_rfl

theorem coupling_mono (hβ : 0 ≤ β) (h : E ⊆ D) :
    coupling β Ω E ≤ coupling β Ω D := by
  intro e
  by_cases he : e.val ∈ E
  · simp [coupling, he, h he]
  · rw [coupling, ite_eq_right he]
    exact coupling_nonneg hβ Ω D e

theorem coupling_internal (β : ℝ) (Ω : Finset Site) (S : Finset Site) :
    coupling β Ω (internalBonds S) = XY.freeCoupling β S Ω := by
  funext e
  simp only [coupling, XY.freeCoupling, mem_internal]

theorem weight_internal (β : ℝ) (o : ↥Ω) (S : Finset Site) :
    weight β o (internalBonds S) = induced β o S := by
  rw [weight, coupling_internal, induced]

private theorem exchange_full (o : ↥Ω) (σ : ↥Ω → Spin 2) :
    exchange (first o) (last o) (coupling betaChi Ω (internalBonds Ω)) σ =
      exchange (start Ω) (stop Ω) (fun _ => betaChi) σ := by
  apply Real.exp_injective
  rw [coupling_internal]
  simp only [exchange, XY.inner_eq]
  refine Eq.trans (induced_weight betaChi o (Finset.Subset.refl Ω) σ) ?_
  change ONModel3D.weight betaChi Ω 0 σ =
    graphWeight (start Ω) (stop Ω) (fun _ => betaChi) (XY.points ↥Ω σ)
  rw [freeGraph_eq Ω betaChi_pos.le]
  exact (Stiffness.PlaneSum.freeGraph_weight betaChi_pos.le Ω σ).symm

theorem cross_full (o : ↥Ω) (a b : ↥Ω → ℝ) :
    cross (first o) (last o) (coupling betaChi Ω (internalBonds Ω)) a b =
      latticeCross Ω a b := by
  rw [latticeCross, Pin.cross_eq_mean, Pin.cross_eq_mean]
  refine congrArg (fun H => LeeYang.mean H (Pin.response b)) ?_
  funext σ
  rw [Stiffness.Slab.act, Stiffness.Slab.act, exchange_full]

theorem cross_le (o : ↥Ω) (hd : Disjoint U S)
    (hE : E ⊆ internalBonds Ω) (hC : UniformCross Ω U S C) (t : ℝ) (ht : 0 < t) :
    cross (first o) (last o) (coupling betaChi Ω E)
      (pinField (region Ω S) t) (pinField (region Ω U) t) ≤ C := by
  rw [pinField_region, pinField_region, cross_swap]
  refine (cross_mono _ _ (coupling_nonneg betaChi_pos.le _ _)
    (coupling_mono betaChi_pos.le hE) (supported_nonneg _ _ ht.le)
    (supported_nonneg _ _ ht.le) le_rfl le_rfl ?_).trans ?_
  · intro x
    by_cases hx : x.val ∈ U
    · simp [supported, Finset.disjoint_left.mp hd hx]
    · simp [supported, hx]
  · rw [cross_full]
    exact hC t ht

theorem coupling_cut (o : ↥Ω) (h : E ⊆ D) (hD : D ⊆ internalBonds Ω)
    (hU : ∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U)
    (e : ↥(incidentBonds Ω)) (he : coupling β Ω E e ≠ coupling β Ω D e) :
    first o e ∈ region Ω U ∧ last o e ∈ region Ω U := by
  have h₁ : e.val ∉ E := by
    intro he'
    exact he (by simp [coupling, he', h he'])
  have h₂ : e.val ∈ D := by
    by_contra hn
    exact he (by simp [coupling, h₁, hn])
  obtain ⟨hs, ht⟩ := mem_internal.mp (hD h₂)
  simpa only [mem_region, first, last, index, dite_eq_left hs, dite_eq_left ht] using
    hU e.val (Finset.mem_sdiff.mpr ⟨h₂, h₁⟩)

/-- A single deletion inside U costs the square of the response of U and S
in the full ambient graph. Prior deletions are unrestricted. -/
theorem marginal_upper_lattice (o : ↥Ω) (h : E ⊆ D) (hD : D ⊆ internalBonds Ω)
    (hU : ∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) (hd : Disjoint U S)
    (hC : UniformCross Ω U S C) (a : ↥Ω → Circle) :
    marginal (region Ω S) (weight betaChi o D) a ≤
      Real.exp (2 * C ^ 2) * marginal (region Ω S) (weight betaChi o E) a :=
  marginal_upper (region_disjoint hd.symm) (coupling_nonneg betaChi_pos.le Ω E)
    (coupling_mono betaChi_pos.le h) (coupling_cut o h hD hU)
    (cross_le o hd (h.trans hD) hC) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
