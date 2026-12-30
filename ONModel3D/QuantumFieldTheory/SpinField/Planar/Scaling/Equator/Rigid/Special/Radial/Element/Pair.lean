module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Heat

/-! The magnetic pair at positive total time. Either time can be zero
because translating both sets of marks does not change the kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Axis.Purity.Insert (Grid)
open Axis.Probe (Letter Traces)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (place_monic)
open Equator.Loop.Time.Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation)
open scoped InnerProductSpace

variable {m n : ℕ} {L : Fin m → Letter} {B : Fin n → Letter} {s : Fin m → ℝ} {d : Fin n → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (g : Grid hν U t)

private theorem half_pair (hs : ∀ i, 0 ≤ s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 ≤ d i) (hj : Function.Injective d)
    {a b : ℝ} (hab : 0 < a+b) (l : Fin (m+n) → Fin 2) (y : Fin (m+n) → Plane) :
    Table.value (normalizedKernel g.Q) (Table.monic l (Y s d ((a+b)/2) ((a+b)/2) y)) =
      normalizedKernel g.Q (m+n) l (Y s d a b y) := by
  have hm := Table.clean_monic l (Y_injective hs hi ht hj hab y) (fun i => Set.mem_range_self i)
  have he := translate_value g hm (clockPoint (a-(a+b)/2))
  rw [place_monic, move_Y s d (add_halves (a+b)).symm,
    Table.value_monic (kernel_symmetric g) l (Y_injective hs hi ht hj hab y)] at he
  exact he

variable (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π X (sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M} {T : Traces hm}

local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)
local notation "κ" => (fun a : ℝ => Equator.Loop.Time.Light.Plane.time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

theorem element_pair (hs : ∀ i, 0 ≤ s i) (hi : Function.Injective s)
    (ht : ∀ i, 0 ≤ d i) (hj : Function.Injective d) {u v : space g.Q}
    (hu : Radial.Magnetic.Reads T L s u) (hv : Radial.Magnetic.Reads T B d v)
    {a b : ℝ} (hab : 0 < a+b) :
    ⟪J₀ u, κ (a+b) (J₀ v)⟫_ℂ =
      ((∫ y, wt g.Q L B y * normalizedKernel g.Q (m+n) (l L B) (Y s d a b y) : ℝ) : ℂ) := by
  have hp : 32*(0:ℝ) < (a+b)/2 := by rw [mul_zero]; exact half_pos hab
  have h := table_entry g hW r hn hs hi ht hj hu hv le_rfl Table.clean_one hp hp 0
  have hR : R₀ (0,0) = 1 := (travel_shift _).zero
  simp only [neg_zero, hR, op_unit g hW (half_pos hab) (half_pos hab), add_halves,
    map_one, one_mul, half_pair g hs hi ht hj hab] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
