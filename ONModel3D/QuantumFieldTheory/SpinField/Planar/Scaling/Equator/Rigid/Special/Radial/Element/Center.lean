module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Join

/-! The physical placement and the Euclidean translation give the same
matrix element for any clean table between plane words at positive times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Metric Set QFTInfra.Foundation
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (place_place place_monic)
open Axis.Probe (Letter Traces)
open Axis.Margin.PlaneWord (planeIntegral coordinates)
open Axis.Purity.Insert (Grid)
open Equator.Loop.Time.Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped InnerProductSpace

variable {m n : ℕ} {L : Fin m → Letter} {B : Fin n → Letter} {s : Fin m → ℝ} {d : Fin n → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)

private theorem centered_integral (L : Fin m → Letter) (B : Fin n → Letter)
    (h : Fin.append s d ∈ timeDomain m n)
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ) :
    planeIntegral (coefficient g.Q m n (l L B) Z z a b)
      (fun i => (β L B i).plane) (Fin.append s d) =
      ∫ y, wt g.Q L B y * Table.value (normalizedKernel g.Q)
        (Table.place (planePoint z) Z * Table.monic (l L B) (Y s d a b y)) := by
  simp only [planeIntegral, coefficient, wt]
  refine integral_congr_ae (.of_forall fun y => ?_)
  obtain ⟨hi, hv⟩ := marks_safe_times h y z hδ ha hb
  have hm := Table.clean_monic (l L B) hi (fun i => mem_range_self i)
  have hc := Table.clean_mul hm (Table.clean_place (clockPoint a) hZ)
    (Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩; exact hv i))
  have he := translate_value g hc (planePoint z - clockPoint a)
  rw [map_mul, place_monic, place_place, add_sub_cancel, centered_marks, mul_comm] at he
  simp only [← he]
  ac_rfl

variable (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M} {T : Traces hm}

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)

theorem table_positive (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 < d i) (hj : Function.Injective d) {u v : space g.Q}
    (hu : Radial.Magnetic.Reads T L s u) (hv : Radial.Magnetic.Reads T B d v)
    {Z : Table} {δ a b : ℝ} (hδ : 0 ≤ δ) (hZ : Z ∈ Table.Clean (ball 0 δ))
    (ha : 16*δ < a) (hb : 16*δ < b) (z : ℂ) :
    ⟪J₀ u, R₀ (0,z) (g.op hW g.cell Z a b (R₀ (0,-z) (J₀ v)))⟫_ℂ =
      ((∫ y, wt g.Q L B y * Table.value (normalizedKernel g.Q)
        (Table.place (planePoint z) Z * Table.monic (l L B) (Y s d a b y)) : ℝ) : ℂ) := by
  have h := plane_entry g hW r hn hs hi ht hj hu hv hδ hZ ha hb z
  rw [centered_integral g L B (append_mem_domain hs hi ht hj) hδ hZ ha hb z] at h
  have hR := travel_shift (translation hν hW g.tends)
  have h₀ : R₀ (0,-z) * R₀ (0,z) = 1 := by
    rw [← hR.add, Prod.mk_add_mk, add_zero, neg_add_cancel]
    exact hR.zero
  have hr (x : Hilbert hν (nested_le U hW) g.tends) : R₀ (0,-z) (R₀ (0,z) x) = x :=
    DFunLike.congr_fun h₀ x
  rw [← (R₀ (0,-z)).inner_map_map, hr]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
