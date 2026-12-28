module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mesh

/-!
# Limits at fixed and vanishing physical widths

To recover a continuum split from the lattice, first send the number of
steps to infinity at a fixed physical width. A diagonal of those rows is
a growing lattice stencil. Its limit identifies the limit of the row values.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Stencil

/-- The row limits converge if every diverging choice of lattice width
has the same limit. No uniform rate in the row parameter is needed. -/
theorem diagonal {f : ℕ → ℕ+ → ℝ} {g : ℕ → ℝ} {L : ℝ}
    (hrow : ∀ᶠ k in atTop, Tendsto (f k) atTop (𝓝 (g k)))
    (hdiag : ∀ R : ℕ → ℕ+, Tendsto R atTop atTop →
      Tendsto (fun k => f k (R k)) atTop (𝓝 L)) : Tendsto g atTop (𝓝 L) := by
  have hsel (k : ℕ) : ∃ R : ℕ+, k ≤ R.val ∧
      (Tendsto (f k) atTop (𝓝 (g k)) → dist (f k R) (g k) ≤ 1 / ((k : ℝ) + 1)) := by
    by_cases ht : Tendsto (f k) atTop (𝓝 (g k))
    · obtain ⟨R, hR, he⟩ := ((tendsto_PNat_val_atTop_atTop.eventually
        (eventually_ge_atTop k)).and (Metric.tendsto_nhds.mp ht _ (by positivity :
          0 < 1 / ((k : ℝ) + 1)))).exists
      exact ⟨R, hR, fun _ => he.le⟩
    · exact ⟨k.succPNat, Nat.le_succ k, fun h => (ht h).elim⟩
  choose R hb he using hsel
  have hR : Tendsto R atTop atTop := by
    refine tendsto_atTop.mpr fun s => ?_
    filter_upwards [eventually_ge_atTop s.val] with k hk using
      (PNat.coe_le_coe _ _).mp (hk.trans (hb k))
  apply (hdiag R hR).congr_dist
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ => dist_nonneg)
    (hrow.mono fun k hk => he k hk)

theorem tendsto_cons {ι : Type*} {m : ℕ} {f : Filter ι}
    {x : ι → Point 2} {y : ι → Config 2 m} {p : Point 2} {q : Config 2 m}
    (hx : Tendsto x f (𝓝 p)) (hy : Tendsto y f (𝓝 q)) :
    Tendsto (fun i => (Fin.cons (x i) (y i) : Config 2 (m+1))) f (𝓝 (Fin.cons p q : Config 2 (m+1))) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  cases j using Fin.cases with
  | zero => exact hx
  | succ j => simpa only [Fin.cons_succ] using tendsto_pi_nhds.mp hy j

theorem mesh_vanishing {t : ℕ → Spacing} (ht : Vanishing t) (R : ℕ → ℕ+) :
    Vanishing (fun k => ratioMesh (t k) (R k)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => (ratioMesh (t k) (R k)).property.le) fun k => ?_
  exact mul_le_of_le_one_right (t k).property.le
    (inv_le_one_of_one_le₀ (by exact_mod_cast (R k).pos))

theorem mesh_mul (t : Spacing) (R : ℕ+) :
    (ratioMesh t R).val * (R.val : ℝ) = t.val := by
  have h : (R.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr R.pos).ne'
  rw [ratioMesh]
  exact inv_mul_cancel_right₀ h _

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

def site (a : Spacing) (x : Point 2) : Site := translationSite a.val x

theorem tendsto_site {ι : Type*} {f : Filter ι} {a : ι → Spacing}
    (ha : Tendsto (fun k => (a k).val) f (𝓝 0))
    {x : ι → Point 2} {p : Point 2} (hx : Tendsto x f (𝓝 p)) :
    Tendsto (fun k => position (a k) (site (a k) (x k))) f (𝓝 p) := by
  apply hx.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun _ => dist_nonneg) fun i => ?_
  rw [dist_comm, dist_eq_norm]
  exact norm_latticePoint_translationSite_sub_le (a i).property _

theorem tendsto_config {ι : Type*} {m : ℕ} {f : Filter ι} {a : ι → Spacing}
    (ha : Tendsto (fun k => (a k).val) f (𝓝 0))
    {y : ι → Config 2 m} {q : Config 2 m} (hy : Tendsto y f (𝓝 q)) :
    Tendsto (fun k => position (a k) ∘ (site (a k) ∘ y k)) f (𝓝 q) :=
  tendsto_pi_nhds.mpr fun i => tendsto_site ha (tendsto_pi_nhds.mp hy i)

theorem position_cons {m : ℕ} (a : Spacing) (x : Site) (y : Fin m → Site) :
    position a ∘ Fin.cons x y = Fin.cons (position a x) (position a ∘ y) :=
  Fin.comp_cons _ _ _

/-- Separation required for passing to the limit in the magnetic pair. -/
def Distinct {m : ℕ} (t : Spacing) (x : Point 2) (y : Config 2 m) : Prop :=
  ∀ j s, let u := (Real.sqrt 2 * t.val) • faceDirection j s
         Function.Injective (Fin.cons (x + u) (Fin.cons (x - u) y))

theorem eventually_distinct {m : ℕ} {t : ℕ → Spacing} {x : ℕ → Point 2}
    {y : ℕ → Config 2 m} {p : Point 2} {q : Config 2 m} (ht : Vanishing t)
    (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q))
    (h : Function.Injective (Fin.cons p q)) :
    ∀ᶠ k in atTop, Distinct (t k) (x k) (y k) := by
  unfold Distinct
  refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
  let u := fun k => (Real.sqrt 2 * (t k).val) • faceDirection j s
  have hu : Tendsto u atTop (𝓝 (0 : Point 2)) := by
    simpa [u] using (ht.const_mul (Real.sqrt 2)).smul_const (faceDirection j s)
  have hp := hx.add hu
  have hm := hx.sub hu
  rw [add_zero] at hp
  rw [sub_zero] at hm
  have ho := (isOpen_injective_config (m+1)).mem_nhds h
  filter_upwards [tendsto_cons hp hy ho, tendsto_cons hm hy ho] with k hk hk'
  refine Fin.cons_injective_iff.mpr ⟨?_, hk'⟩
  rintro ⟨i, hi⟩
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, sub_eq_add_neg] at hi
    exact smul_ne_zero (mul_ne_zero (by positivity) (t k).property.ne')
      (faceDirection_ne_zero j s) (neg_eq_self.mp (add_left_cancel hi))
  | succ i =>
    rw [Fin.cons_succ] at hi
    exact (Fin.cons_injective_iff.mp hk).1 ⟨i, hi⟩

end Stencil

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
