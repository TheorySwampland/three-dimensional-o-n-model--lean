module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Price

/-!
# Products of windows as sums over tuples of sites

The windows of the first component lie behind the mirror and those of
the second component in front of it. Every site product is then a
positive folded word, so partial sums over tuples are ordered inside
all expectations in finite volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source

open Critical NonGaussian MeasureTheory
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Displacement.Fold (Positive leg plus minus top side pair scale support M count)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ k : ℕ} {l : Fin k → Fin 2}
  {Y : Finset (Fin k → Site)}

/-- The sites of one window. -/
def sites (ρ : ℕ) (i : Fin 2) : Finset Site := (support ρ ρ).image (top i)

/-- The product of the components l at the sites x. -/
def place (l : Fin k → Fin 2) (x : Fin k → Site) : Observable := ∏ i, leg (l i) (x i)

theorem place_apply (l : Fin k → Fin 2) (x : Fin k → Site) (σ : SpinConfiguration 2) :
    place l x σ = ∏ i, (σ (x i)).val (l i) := by
  rw [place, Finset.prod_apply]
  rfl

def tuples (ρ : ℕ) (l : Fin k → Fin 2) : Finset (Fin k → Site) :=
  Fintype.piFinset fun i => sites ρ (l i)

/-- A partial sum of the product of windows. -/
def cloud (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℕ) (l : Fin k → Fin 2)
    (Y : Finset (Fin k → Site)) : Observable :=
  ∑ x ∈ Y, ((scale ν ρ)⁻¹ ^ k) • place l x

theorem cloud_apply (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℕ) (l : Fin k → Fin 2)
    (Y : Finset (Fin k → Site)) (σ : SpinConfiguration 2) :
    cloud ν ρ l Y σ = ∑ x ∈ Y, (scale ν ρ)⁻¹ ^ k * ∏ i, (σ (x i)).val (l i) := by
  rw [cloud, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (place_apply l x σ)

theorem side_sites (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℕ) (i : Fin 2)
    (σ : SpinConfiguration 2) :
    side ν ρ ρ i σ = ∑ x ∈ sites ρ i, (scale ν ρ)⁻¹ * (σ x).val i := by
  rw [Displacement.Fold.side_eq, Finset.sum_apply, sites,
    Finset.sum_image fun x _ y _ h => Displacement.Fold.top_injective i h]
  rfl

/-- The full sum is the product of the windows. -/
theorem cloud_tuples (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℕ) (l : Fin k → Fin 2) :
    cloud ν ρ l (tuples ρ l) = ∏ i, side ν ρ ρ (l i) := by
  funext σ
  rw [cloud_apply, Finset.prod_apply]
  simp only [side_sites]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem cloud_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℕ) (l : Fin k → Fin 2) :
    cloud ν ρ l (tuples ρ l) = pair ν ρ ρ (count l 0) (count l 1) := by
  rw [cloud_tuples, Displacement.Fold.prod_colors l (side ν ρ ρ), pair]

theorem sites_box {i : Fin 2} {x : Site} (hx : x ∈ sites ρ i) : x ∈ box (2 * ρ) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  refine (Displacement.Fold.top_mem i).mpr ?_
  have h := Displacement.Fold.support_iff.mp hy
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff] at h ⊢
  intro j
  have hj := h j
  by_cases hz : j = 0
  · subst hz
    simp only [Displacement.Fold.offset, Pi.sub_apply, Pi.single_eq_same] at hj
    push_cast
    omega
  · simp only [Displacement.Fold.offset, Pi.sub_apply, Pi.single_eq_of_ne hz, sub_zero] at hj
    push_cast
    omega

theorem tuples_box {x : Fin k → Site} (hx : x ∈ tuples ρ l) (i : Fin k) : x i ∈ box (2 * ρ) :=
  sites_box (Fintype.mem_piFinset.mp hx i)

theorem leg_positive {i : Fin 2} {x : Site} (hx : x ∈ sites ρ i) : Positive (leg i x) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have h := (Positive.plus i y).add (Positive.minus i y
    (Displacement.Fold.support_nonneg le_rfl hy))
  have he : leg i (top i y) = (1 / 2 : ℝ) • (plus i y + minus i y) := by
    rw [Displacement.Fold.plus_top, Displacement.Fold.minus_top]
    funext σ
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [he]
  exact h.smul (by norm_num)

theorem place_positive {x : Fin k → Site} (hx : x ∈ tuples ρ l) : Positive (place l x) := by
  classical
  unfold place
  have hm (s : Finset (Fin k)) : Positive (∏ i ∈ s, leg (l i) (x i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact .one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (leg_positive (Fintype.mem_piFinset.mp hx i)).mul ih
  exact hm _

theorem cloud_positive (ν : ProbabilityMeasure (SpinConfiguration 2)) (hY : Y ⊆ tuples ρ l) :
    Positive (cloud ν ρ l Y) :=
  .sum fun _ hx => (place_positive (hY hx)).smul
    (pow_nonneg (inv_nonneg.mpr (Displacement.Fold.scale_nonneg ν ρ)) k)

theorem cloud_continuous (ν : ProbabilityMeasure (SpinConfiguration 2)) (hY : Y ⊆ tuples ρ l) :
    Continuous (cloud ν ρ l Y) := (cloud_positive ν hY).continuous

theorem place_depends (l : Fin k → Fin 2) {x : Fin k → Site} {n : ℕ} (hx : ∀ i, x i ∈ box n) :
    DependsOn (place l x) (box n : Set Site) := fun σ τ h => by
  rw [place_apply, place_apply]
  exact Finset.prod_congr rfl fun i _ => by rw [h (x i) (hx i)]

theorem cloud_depends (ν : ProbabilityMeasure (SpinConfiguration 2)) (hY : Y ⊆ tuples ρ l) :
    DependsOn (cloud ν ρ l Y) (box (2 * ρ) : Set Site) := fun σ τ h => by
  rw [cloud, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x hx => congrArg ((scale ν ρ)⁻¹ ^ k * ·)
    (place_depends l (tuples_box (hY hx)) h)

theorem cloud_split (ν : ProbabilityMeasure (SpinConfiguration 2)) (hY : Y ⊆ tuples ρ l) :
    cloud ν ρ l (tuples ρ l) = cloud ν ρ l Y + cloud ν ρ l (tuples ρ l \ Y) := by
  rw [cloud, cloud, cloud, add_comm]
  exact (Finset.sum_sdiff hY).symm

/-- A partial sum has the smaller second moment in every finite volume. -/
theorem cloud_square (ν : ProbabilityMeasure (SpinConfiguration 2)) (hY : Y ⊆ tuples ρ l)
    (n : ℕ) : (∫ σ, cloud ν ρ l Y σ ^ 2 ∂(freeCube n).toMeasure) ≤
      ∫ σ, cloud ν ρ l (tuples ρ l) σ ^ 2 ∂(freeCube n).toMeasure := by
  have hp := cloud_positive ν hY
  have hq := cloud_positive ν (Finset.sdiff_subset (s := tuples ρ l) (t := Y))
  have hs := cloud_split ν hY
  have hi {F : Observable} (hF : Continuous F) : Integrable F (freeCube n).toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz := ((hq.mul ((hp.add hp).add hq)).finite (4 * n))
  have hd := integral_sub (hi ((cloud_continuous (l := l) (ρ := ρ) ν subset_rfl).pow 2))
    (hi (hp.continuous.pow 2))
  refine sub_nonneg.mp (le_of_le_of_eq ?_ hd)
  refine hz.trans_eq (integral_congr_ae (.of_forall fun σ => ?_))
  have hσ := congrFun hs σ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hσ ⊢
  rw [hσ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source
end
