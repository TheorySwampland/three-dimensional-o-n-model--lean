module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two sides of a collar have bounded relative entropy with respect
to the law that resamples them independently given the retained digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Filter Finset MeasureTheory UniqueCFT.Entropy
open Critical (Spacing)
open Scaling.Equator Scaling.Equator.Loop.Time
open Scaling.Equator.Arm.Opening.Guard (coordinate_le)
open Scaling.Equator.Prior.Square (shannon)
open Recovery.Plane.Contact (planePosition)
open scoped Topology Classical

theorem sum_log_splitWeight {α : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {D X Y : Finset α} (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y) :
    (∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w *
      Real.log (UniqueCFT.Entropy.weight μ w / Law.splitWeight μ X Y w)) =
      cmi (shannon μ) X (D \ (X ∪ Y)) Y := by
  let Z := D \ (X ∪ Y)
  have hz : Z ⊆ D := sdiff_subset
  have hZY : Z ∪ Y = D \ X := by
    apply Finset.ext
    intro i
    have hx := @hX i
    have hy := @hY i
    have hd' : ¬ (i ∈ X ∧ i ∈ Y) := fun h => disjoint_left.mp hd h.1 h.2
    simp only [Z, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hXYZ : X ∪ Z ∪ Y = D := by
    rw [union_assoc, hZY, union_sdiff_of_subset hX]
  rw [cmi, hXYZ, hZY]
  have h := Hole.Entropy.sum_log_reference μ X (univ : Finset Unit)
    (fun _ => X) (fun _ => Z) (fun _ => hX) (fun _ => hz)
  simp only [Finset.prod_const, Fintype.card_unit, card_univ, pow_one,
    Finset.sum_const, one_nsmul] at h
  simp_rw [Law.splitWeight_factor μ hX hY hd]
  change _ = shannon μ (X ∪ Z) + shannon μ (D \ X) - shannon μ Z - shannon μ D
  rw [h]
  ring

private def sites (a : ℕ → Spacing) (X : Set ℂ) : Light.Patch :=
  fun i n => (Plane.layer n).filter fun x => planePosition (a i) x ∈ X

private theorem sites_bits (a : ℕ → Spacing) (X : Set ℂ) (p : Light.Index) :
    (sites a X).bits p = Law.bits a X p := by
  ext b
  simp only [Light.Patch.bits, sites, Plane.mem_block, Law.mem_bits,
    Light.Patch.total, mem_filter]
  tauto

private theorem core_partition {β : Type*} [DecidableEq β] {D X Y : Finset β}
    (hX : X ⊆ D) (hY : Y ⊆ D) (hXY : Disjoint X Y) :
    D \ (X ∪ (D \ (X ∪ Y))) = Y := by
  apply Finset.ext
  intro k
  have hx := @hX k
  have hy := @hY k
  have hd : ¬ (k ∈ X ∧ k ∈ Y) := fun h => disjoint_left.mp hXY h.1 h.2
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

private theorem place_bounded (a : Spacing) (x : Sweep.Site) {K : ℝ}
    (hK : 0 ≤ K) (hx : ‖planePosition a x‖ ≤ K) :
    ‖Plane.place x‖ ≤ K / a.val := by
  have ha : 0 < a.val := a.property
  have hRe := (Complex.abs_re_le_norm (planePosition a x)).trans hx
  have hIm := (Complex.abs_im_le_norm (planePosition a x)).trans hx
  change |a.val * (x 0 : ℝ)| ≤ K at hRe
  change |a.val * (x 1 : ℝ)| ≤ K at hIm
  rw [abs_mul, abs_of_pos ha] at hRe hIm
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hK ha.le)).mpr fun j => ?_
  rw [Int.norm_eq_abs]
  fin_cases j
  · simpa [Plane.place] using (div_nonneg hK ha.le)
  · simpa [Plane.place] using (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hRe)
  · simpa [Plane.place] using (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hIm)

private theorem distance_le (a : Spacing) (x y : Sweep.Site) :
    dist (planePosition a x) (planePosition a y) ≤
      (2 * a.val) * ‖Plane.place x - Plane.place y‖ := by
  have hRe := coordinate_le (Plane.place x) (Plane.place y) 1
  have hIm := coordinate_le (Plane.place x) (Plane.place y) 2
  simp only [Plane.place, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_two] at hRe hIm
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, planePosition]
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos a.property]
  calc
    _ ≤ a.val * ‖Plane.place x - Plane.place y‖ +
        a.val * ‖Plane.place x - Plane.place y‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hRe a.property.le)
        (mul_le_mul_of_nonneg_left hIm a.property.le)
    _ = _ := by ring

theorem entropy {U : Ultrafilter ℕ} {t : ℕ → ℝ} {a : ℕ → Spacing}
    (ht : Tendsto t U atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {X Y : Set ℂ} (hX : Bornology.IsBounded X) {δ : ℝ} (hδ : 0 < δ)
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, δ ≤ dist x y) :
    ∃ C : ℝ, ∀ᶠ p in Light.mesh U,
      ∑ w : Law.Words p, Law.mass p w * Real.log (Law.mass p w / Law.reference a X Y p w) ≤ C := by
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp hX
  have hd : Disjoint X Y := Set.disjoint_left.mpr fun x hx hy => by
    have h := hXY x hx x hy
    rw [dist_self] at h
    exact hδ.not_ge h
  let P := sites a X
  let Q := sites a Y
  let Z : Light.Patch := fun i n => Plane.layer n \ (P i n ∪ Q i n)
  have hP (i n : ℕ) : P i n ⊆ Plane.layer n := filter_subset _ _
  have hQ (i n : ℕ) : Q i n ⊆ Plane.layer n := filter_subset _ _
  have hPQ (i n : ℕ) : Disjoint (P i n) (Q i n) :=
    disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hgeom : ∀ i n, P i n ⊆ Plane.layer n ∧ Z i n ⊆ Plane.layer n ∧
        Disjoint (P i n) (Z i n) ∧
        (∀ x ∈ P i n, ‖Plane.place x‖ ≤ max K 0 * Real.exp (t i)) ∧
        (∀ x ∈ P i n, ∀ y ∈ Plane.layer n \ (P i n ∪ Z i n),
          (δ/2) * Real.exp (t i) ≤ ‖Plane.place x - Plane.place y‖) := by
    intro i n
    refine ⟨hP i n, sdiff_subset, disjoint_left.mpr (fun x hx hz =>
      (mem_sdiff.mp hz).2 (mem_union_left _ hx)), ?_, ?_⟩
    · intro x hx
      have h := place_bounded (a i) x (le_max_right K 0)
        ((hK _ (mem_filter.mp hx).2).trans (le_max_left K 0))
      rwa [he, div_inv_eq_mul] at h
    · intro x hx y hy
      change y ∈ Plane.layer n \ (P i n ∪ (Plane.layer n \ (P i n ∪ Q i n))) at hy
      rw [core_partition (hP i n) (hQ i n) (hPQ i n)] at hy
      have hg := (hXY _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2).trans (distance_le (a i) x y)
      have hr : 0 < Real.exp (t i) := Real.exp_pos _
      rw [he, mul_comm (2 : ℝ), mul_assoc, ← div_eq_inv_mul] at hg
      have hg' := (le_div_iff₀ hr).mp hg
      linarith only [hg']
  obtain ⟨C,_,hC⟩ := Hole.Area.bounded (U : Filter ℕ) P Z (fun i => Real.exp (t i))
    (K := max K 0) (s := δ/2) (half_pos hδ) (Real.tendsto_exp_atTop.comp ht)
    (.of_forall fun i => .of_forall (hgeom i))
  refine ⟨C,hC.mono fun p hp => ?_⟩
  have hZ : Z.bits p = Light.Patch.total p \ (Law.bits a X p ∪ Law.bits a Y p) := by
    change Plane.block p.2.2 (Plane.layer p.2.1 \ (P p.1 p.2.1 ∪ Q p.1 p.2.1)) = _
    rw [Plane.block_sdiff, Plane.block_union]
    change Light.Patch.total p \ (P.bits p ∪ Q.bits p) = _
    rw [sites_bits, sites_bits]
  change (∑ w : Law.Words p, Law.mass p w *
    Real.log (Law.mass p w / Law.splitWeight _ (Law.bits a X p) (Law.bits a Y p) w)) ≤ C
  rw [sum_log_splitWeight _ (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd)]
  rw [show P.bits p = Law.bits a X p from sites_bits .., hZ,
    core_partition (Law.bits_le a X p) (Law.bits_le a Y p) (Law.bits_disjoint a X Y p hd)] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
