module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Pair
import Mathlib.Tactic.FinCases

/-! The matrix element between a future packet and a translated
vacuum insertion. The transverse translation is applied to the
insertion, leaving the reflected marks at their original locations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization space project common)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Thermal.Dose.Transport.Physical (inverse inverse_apply inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Equator.Quiet.Level.Disk (physical_radius scale_one scale_keeps kelvinChange kelvin_pairs)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "J" => j c hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)
local notation "hm₀" => common hν g.raw g.vanishing g.limit hn


open QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (place_monic place_place)
open Planar.Recovery.Plane (vacuum vacuum_ae)
open Planar.Recovery.Plane.Embedding (j_vacuum)
open Axis.Purity.Insert.Vacuum (packet packet_ae factor)
open Element (marks planePoint clockPoint Admissible coefficient boxOf)
open FirstZero.Ball (integrate)
open Metric
open Set

variable {n : ℕ} {f : Fin n → RealTest} {a δ : ℝ}

def position (a : ℝ) (z : ℂ) := clockPoint a + planePoint z

def reflect (x : Config 2 n) : Config 2 n := reverseTime 2 ∘ x

def placed (Q : FieldLaw 2) (l : Fin n → Fin 2) (w : Point 2) (Z : Table)
    (x : Config 2 n) : ℝ :=
  Table.value (normalizedKernel Q) (Table.place w Z * Table.monic l (reflect x))

private theorem append_zero {α : Type*} (l : Fin n → α) (q : Fin 0 → α) : Fin.append l q = l :=
  Fin.append_right_nil l q rfl

private theorem translate_marks (z : ℂ) (a : ℝ) (x : Config 2 n) :
    (fun i => Element.marks n 0 z a a x i + planePoint z) = reflect x := by
  rw [Element.marks,append_zero]
  funext i k
  change reverseTime 2 (planePoint (-z) + x i) k + planePoint z k = reverseTime 2 (x i) k
  fin_cases k <;> simp [planePoint,reverseTime]

private theorem pair_integral (l : Fin n → Fin 2) (hf : Admissible f)
    {Z : Table} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (z : ℂ) :
    (∫ x : Config 2 (n+0), (∏ i, Fin.append f Fin.elim0 i (x i)) *
      coefficient g.Q n 0 (Fin.append l Fin.elim0) Z z a a x) =
    Axis.Purity.Insert.Vacuum.factor g.Q n * integrate (placed g.Q l (position a z) Z) f := by
  rw [integrate,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [append_zero,coefficient,Nat.add_zero]
  by_cases hx : (∏ i, f i (x i)) = 0
  · rw [hx,zero_mul,mul_zero,mul_zero]
  have hm : x ∈ boxOf f :=
    fun i _ => subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  have hq : Admissible (n := 0) Fin.elim0 :=
    ⟨fun i => i.elim0,fun i => i.elim0,fun {i} => i.elim0⟩
  obtain ⟨hi,hv⟩ := Element.marks_safe hf hq (x := x) (by rw [append_zero]; exact hm) z hδ ha ha
  have hc := Table.clean_mul (Table.clean_monic l hi (fun i => mem_range_self i))
    (Table.clean_place (clockPoint a) hZ)
    (Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩; exact hv i))
  have he := Element.translate_value g hc (planePoint z)
  rw [map_mul,place_monic,place_place] at he
  erw [translate_marks (n := n) z a x,mul_comm] at he
  rw [← he,mul_comm]
  exact mul_assoc ..

theorem pair (l : Fin n → Fin 2) (hf : Admissible f)
    {Z : Table} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (z : ℂ) :
    ⟪J (project g.Q (packet g l f)),R (0,z) (g.op hW g.cell Z a a Ω)⟫_ℂ =
    ((Axis.Purity.Insert.Vacuum.factor g.Q n * integrate (placed g.Q l (position a z) Z) f : ℝ) : ℂ) := by
  have hq : Admissible (n := 0) Fin.elim0 :=
    ⟨fun i => i.elim0,fun i => i.elim0,fun {i} => i.elim0⟩
  have hv : ⇑(vacuum g.Q).val =ᵐ[g.Q.toMeasure] Element.evaluate
      (Element.tests (m := 0) Fin.elim0 Fin.elim0) := by
    filter_upwards [vacuum_ae g.Q] with w hw
    simp only [hw,Element.evaluate,Fin.prod_univ_zero,Complex.ofReal_one]
  have h := Element.smooth g hW c hn l hf Fin.elim0 hq
    (u := packet g l f) (packet_ae g l f) hv hδ hZ ha ha z
  have hj : J (project g.Q (vacuum g.Q).val) = Ω := by
    rw [show project g.Q (vacuum g.Q).val = vacuum g.Q from
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _]
    exact j_vacuum c hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
  have hR := travel_shift (translation hν hW g.tends)
  have h₀ : R (0,-z) * R (0,z) = 1 := by
    rw [← hR.add,Prod.mk_add_mk,add_zero,neg_add_cancel]
    exact hR.zero
  have hr (x : H) : R (0,-z) (R (0,z) x) = x := DFunLike.congr_fun h₀ x
  rw [hj,stationary (g := g) hW,pair_integral g l hf hδ hZ ha z] at h
  rw [← (R (0,-z)).inner_map_map,hr]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
