module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Entropy
import Mathlib.Tactic.Linarith

/-! A single entropy bound controls the thermal split reference over
all sufficiently late rows, volumes and resolutions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Filter Finset MeasureTheory UniqueCFT.Entropy
open Critical (Spacing)
open Scaling.Equator Scaling.Equator.Loop.Time
open Scaling.Equator.Arm.Opening.Guard (coordinate_le)
open Scaling.Equator.Prior.Square (shannon)
open Recovery.Plane.Contact (planePosition)
open scoped Topology Classical

open Recovery.Plane.Arm.Collar (sum_log_splitWeight sites sites_bits core_partition place_bounded distance_le)

theorem entropy (β : ℕ → Length.Band) (hb : Sheet.Block) {U : Ultrafilter ℕ} {t : ℕ → ℝ} {a : ℕ → Spacing}
    (ht : Tendsto t U atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ} (hX : Bornology.IsBounded X) {δ : ℝ} (hδ : 0 < δ)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) :
    ∃ C : ℝ, ∀ᶠ p in Light.mesh U,
      ∑ w : Law.Words p, Law.mass β p w * Real.log (Law.mass β p w / Law.reference β a X Y p w) ≤ C := by
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hX
  have hd : Disjoint X Y := Set.disjoint_left.mpr fun x hx hy => by
    have h := hXY x hx x hy
    rw [dist_self] at h
    exact hδ.not_ge h
  let P := sites a X
  let Q := sites a Y
  let Z : Light.Patch := fun i n => Equator.Plane.layer n \ (P i n ∪ Q i n)
  have hP (i n : ℕ) : P i n ⊆ Equator.Plane.layer n := filter_subset _ _
  have hQ (i n : ℕ) : Q i n ⊆ Equator.Plane.layer n := filter_subset _ _
  have hPQ (i n : ℕ) : Disjoint (P i n) (Q i n) :=
    disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hgeom : ∀ i n, P i n ⊆ Equator.Plane.layer n ∧ Z i n ⊆ Equator.Plane.layer n ∧
        Disjoint (P i n) (Z i n) ∧
        (∀ x ∈ P i n, ‖Equator.Plane.place x‖ ≤ max K 0 * Real.exp (t i)) ∧
        (∀ x ∈ P i n, ∀ y ∈ Equator.Plane.layer n \ (P i n ∪ Z i n),
          (δ/2) * Real.exp (t i) ≤ ‖Equator.Plane.place x - Equator.Plane.place y‖) := by
    intro i n
    refine ⟨hP i n, sdiff_subset, disjoint_left.mpr (fun x hx hz =>
      (mem_sdiff.mp hz).2 (mem_union_left _ hx)), ?_, ?_⟩
    · intro x hx
      have h := place_bounded (a i) x (le_max_right K 0)
        ((hK _ (mem_filter.mp hx).2).trans (le_max_left K 0))
      rwa [he, div_inv_eq_mul] at h
    · intro x hx y hy
      change y ∈ Equator.Plane.layer n \ (P i n ∪ (Equator.Plane.layer n \ (P i n ∪ Q i n))) at hy
      rw [core_partition (hP i n) (hQ i n) (hPQ i n)] at hy
      have hg := (hXY _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2).trans (distance_le (a i) x y)
      have hr : 0 < Real.exp (t i) := Real.exp_pos _
      rw [he, mul_comm (2 : ℝ), mul_assoc, ← div_eq_inv_mul] at hg
      have hg' := (le_div_iff₀ hr).mp hg
      linarith only [hg']
  obtain ⟨C,_,hC⟩ := Opening.Buffer.bounded β hb (U : Filter ℕ) P Z (fun i => Real.exp (t i))
    (K := max K 0) (s := δ/2) (half_pos hδ) (Real.tendsto_exp_atTop.comp ht)
    (.of_forall fun i => .of_forall (hgeom i))
  refine ⟨C,hC.mono fun p hp => ?_⟩
  have hZ : Z.bits p = Light.Patch.total p \ (Law.bits a X p ∪ Law.bits a Y p) := by
    change Equator.Plane.block p.2.2 (Equator.Plane.layer p.2.1 \ (P p.1 p.2.1 ∪ Q p.1 p.2.1)) = _
    rw [Equator.Plane.block_sdiff, Equator.Plane.block_union]
    change Light.Patch.total p \ (P.bits p ∪ Q.bits p) = _
    rw [sites_bits, sites_bits]
  change (∑ w : Law.Words p, Law.mass β p w *
    Real.log (Law.mass β p w / Law.splitWeight _ (Law.bits a X p) (Law.bits a Y p) w)) ≤ C
  rw [sum_log_splitWeight _ (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd)]
  rw [show P.bits p = Law.bits a X p from sites_bits .., hZ,
    core_partition (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd)] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
