module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import NonzeroQFT.AngularVolume
import Mathlib.MeasureTheory.Function.Floor

/-!
# The current read at its bond midpoint

Assign to each position the nearest spin or the nearest bond midpoint.
These sites are within one lattice spacing of the position. The strong
limit is therefore the same as for the half-open cells.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (position)
open PointSplitting (StrongLimit Slot Probe site displacement density)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {γ : ℝ}
  {G : Mixed} {a : ℕ → Spacing} {n : ℕ}

/-- The actual slots for one positive bond and n spins. -/
def bondSlots (i : Fin 3) (l : Fin n → Fin 2) : Fin (n + 1) → Slot :=
  Fin.cons (.inr (.bond i)) (.inl ∘ l)

theorem displacement_bond (i : Fin 3) : displacement (Pi.single i 1) = Pi.single i 1 := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [displacement]
  · simp [displacement, h]

theorem polarization_bond (k : ℕ) (i : Fin 3) : (Probe.bond i).polarization k = axis i := by
  change (radius (displacement (Pi.single i 1)))⁻¹ • displacement (Pi.single i 1) = _
  have hr : radius (Pi.single i 1 : Point 2) = 1 := by
    simp [radius, Pi.single_apply, ite_pow]
  rw [displacement_bond, hr, inv_one, one_smul]
  rfl

/-- The point splitting notation gives the same lattice correlation. -/
theorem correlation_bond (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : Spacing) (k : ℕ) (i : Fin 3) (l : Fin n → Fin 2) (p : Fin (n + 1) → Site) :
    latticeCorrelation ν (PointSplitting.observable ν z k) a (bondSlots i l) p =
      latticeCorrelation ν (observable z) a (slots i l) p := by
  refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun j _ => ?_)
  refine Fin.cases ?_ (fun m => rfl) j
  change a.val⁻¹ ^ 2 * bond betaChi i (p 0) σ =
    a.val⁻¹ ^ 2 * ∑ j, (Pi.single i 1 : Point 2) j * bond betaChi j (p 0) σ
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem site_near (b : Spacing) (k : ℕ) (i : Fin 3) (l : Fin n → Fin 2) (j : Fin (n + 1))
    (x : Point 2) : ‖position b (site b k (bondSlots i l j) x) - x‖ ≤ b.val := by
  have hb : 0 < b.val := b.property
  have key (s v : ℝ) (hv : |v| ≤ 1) :
      |b.val * (round (s / b.val - v / 2) : ℝ) - s| ≤ b.val := by
    have hr := abs_sub_round (s / b.val - v / 2)
    have he : b.val * (round (s / b.val - v / 2) : ℝ) - s =
        b.val * (-(s / b.val - v / 2 - round (s / b.val - v / 2)) - v / 2) := by
      have hs : b.val * (s / b.val) = s := mul_div_cancel₀ s hb.ne'
      linear_combination hs
    rw [he, abs_mul, abs_of_pos hb]
    refine mul_le_of_le_one_right hb.le ?_
    rw [← Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two]
    linarith
  refine (pi_norm_le_iff_of_nonneg hb.le).mpr fun m => ?_
  refine Fin.cases ?_ (fun q => ?_) j
  · refine key (x m) (displacement (Pi.single i 1) m) ?_
    rw [displacement_bond]
    exact (norm_le_pi_norm (Pi.single i (1 : ℝ) : Point 2) m).trans_eq
      (by rw [Pi.norm_single, norm_one])
  · exact key (x m) 0 (by simp)

/-- Convergence is uniform near separated positions, so the nearest site
may replace the lower corner of the cell. -/
theorem site_tendsto (hG : HasLatticeCorrelations ν (observable z) G)
    (hc : ∀ n l, ContinuousOn (G n l) {x | Function.Injective x}) (ha : Vanishing a)
    (l : Fin n → Label) {p : ℕ → Fin n → Site} {X : Config 2 n} (hX : Function.Injective X)
    (hp : ∀ k j, ‖position (a k) (p k j) - X j‖ ≤ (a k).val) :
    Tendsto (fun k => latticeCorrelation ν (observable z) (a k) l (p k)) atTop (𝓝 (G n l X)) := by
  have ho := (Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds hX
  obtain ⟨A, hK, hs, hA⟩ := LocallyCompactSpace.local_compact_nhds _ _ ho
  let Y (k : ℕ) : Config 2 n := fun j m => position (a k) (p k j) m + (a k).val / 2
  have hY (k : ℕ) : Collision.cell (a k) ∘ Y k = p k := by
    funext j m
    have hk : (a k).val ≠ 0 := (a k).property.ne'
    change ⌊((a k).val * (p k j m : ℝ) + (a k).val / 2) / (a k).val⌋ = p k j m
    rw [show ((a k).val * (p k j m : ℝ) + (a k).val / 2) / (a k).val = p k j m + 1 / 2 by
      field_simp, Int.floor_eq_iff]
    constructor <;> linarith
  have hd (k : ℕ) : ‖Y k - X‖ ≤ 2 * (a k).val := by
    have h0 := (a k).property.le
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun m => ?_
    have h1 := (norm_le_pi_norm (position (a k) (p k j) - X j) m).trans (hp k j)
    rw [Real.norm_eq_abs, abs_le] at h1 ⊢
    simp only [Pi.sub_apply, Y] at h1 ⊢
    constructor <;> linarith
  have ht : Tendsto Y atTop (𝓝 X) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hd ?_)
    simpa only [mul_zero] using ha.const_mul 2
  have hu : TendstoUniformlyOn (fun k (x : Config 2 n) =>
      latticeCorrelation ν (observable z) (a k) l (Collision.cell (a k) ∘ x)) (G n l) atTop A :=
    fun u hu => (vanishing_atBot ha).eventually (hG n l [] A hA (fun x hx => hs hx) u hu)
  have hw : Tendsto Y atTop (𝓝[A] X) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (ht.eventually hK)
  refine (hu.tendsto_comp ((hc n l).mono hs X (mem_of_mem_nhds hK)) hw).congr fun k => ?_
  rw [hY k]

/-- S21 (1) in the notation of independent lattice point splittings. The
first slot is one positive bond, and no other slot is separated from it. -/
theorem bond_strongLimit (hb : BondBound ν z γ) (hγ : 0 ≤ γ) (hγ' : γ < 3 / 4)
    (hG : HasLatticeCorrelations ν (observable z) G)
    (hc : ∀ n l, ContinuousOn (G n l) {x | Function.Injective x}) (ha : Vanishing a) (i : Fin 3)
    (l : Fin n → Fin 2) :
    StrongLimit (fun k x => latticeCorrelation ν (PointSplitting.observable ν z k) (a k)
      (bondSlots i l) (fun j => site (a k) k (bondSlots i l j) (x j)))
      (fun k => density G l ((Probe.bond i).polarization k)) := by
  have he (k : ℕ) : density G l ((Probe.bond i).polarization k) = G (n + 1) (slots i l) := by
    rw [polarization_bond]
    rfl
  have hm (b : Spacing) (k : ℕ) :
      Measurable fun (x : Config 2 (n + 1)) j => site b k (bondSlots i l j) (x j) := by
    refine Measurable.of_eval fun j => Measurable.of_eval fun m => ?_
    unfold site
    simp only [round_eq]
    have hj : Measurable fun x : Config 2 (n + 1) => x j := measurable_pi_apply j
    have hx : Measurable fun x : Config 2 (n + 1) => x j m := (measurable_pi_apply m).comp hj
    exact Int.measurable_floor.comp (((hx.div_const _).sub_const _).add_const _)
  simp only [correlation_bond, he]
  refine strongLimit_of_dominated (subcritical_exponent hγ hγ' n)
    (fun k => ((measurable_of_countable (latticeCorrelation ν (observable z) (a k)
      (slots i l))).comp (hm (a k) k)).aestronglyMeasurable)
    (fun _ => limit_measurable hG ha _)
    (correlation_dominated hb hγ ha i l fun k X j => site_near (a k) k i l j (X j))
    (limit_dominated hb hγ hG ha i l) fun X hX => ?_
  simpa only [sub_self] using (site_tendsto hG hc ha (slots i l) hX fun k j =>
    site_near (a k) k i l j (X j)).sub_const (G (n + 1) (slots i l) X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
