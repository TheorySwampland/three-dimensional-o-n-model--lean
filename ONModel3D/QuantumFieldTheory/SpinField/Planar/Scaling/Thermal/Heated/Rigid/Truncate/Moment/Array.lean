module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Tail

/-! The diagonal and two-site bounds for a sparse array of translated tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

open Stress.Fixed.Construction.Displacement.Posterior (magnitude)

variable {β C A H : ℝ} {d r s p b : ℕ} {z : Site → Site} {X : Observable}

/-- Absolute moment at one translated site of the array. -/
def atCell (p : ℕ) (X : Observable) (v : Site) : Observable :=
  fun σ => |shift v X σ|^p

def singles (d p : ℕ) (z : Site → Site) (X : Observable) : Observable :=
  fun σ => ∑ u ∈ box d, atCell p X (z u) σ

def doubles (d p : ℕ) (z : Site → Site) (X : Observable) : Observable :=
  fun σ => ∑ u ∈ box d, ∑ v ∈ (box d).erase u, atCell p X (z u) σ * atCell p X (z v) σ

theorem atCell_bounded (hX : Continuous X) (p : ℕ) (v : Site) :
    IsBoundedObservable (atCell p X v) :=
  .of_continuous ((shift_continuous v hX).abs.pow p)

theorem singles_int (μ : ProbabilityMeasure (SpinConfiguration 2))
    (d p : ℕ) (z : Site → Site) (hX : Continuous X) :
    Integrable (singles d p z X) μ.toMeasure :=
  integrable_finsetSum _ fun _ _ => (atCell_bounded hX p _).integrable _

theorem doubles_int (μ : ProbabilityMeasure (SpinConfiguration 2))
    (d p : ℕ) (z : Site → Site) (hX : Continuous X) :
    Integrable (doubles d p z X) μ.toMeasure :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    ((atCell_bounded hX p _).mul (atCell_bounded hX p _)).integrable _

theorem singles_bound [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hs : 2*r ≤ s)
    (hz : ∀ u ∈ box d, z u ∈ box s) (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    (hm : normMoment β r p X ≤ H) :
    (∫ σ, singles d p z X σ ∂(freeCube β s).toMeasure) ≤ count d * (C * H) := by
  unfold singles
  rw [integral_finsetSum _ (fun i _ => (atCell_bounded hX p (z i)).integrable _),
    count,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun u hu =>
    (h.moment hr hs (hz u hu) ⟨.of_continuous hX,hd⟩ p).trans
      (mul_le_mul_of_nonneg_left hm h.pos.le)

theorem doubles_bound [Coupling β] (h : Costs β b C A) (hr : b ≤ r) (hs : 2*r ≤ s)
    (hz : ∀ u ∈ box d, z u ∈ box s)
    (hsep : ∀ u v, u ≠ v → 16*(r:ℝ) < dist (z u) (z v))
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site))
    (hm : normMoment β r p X ≤ H) :
    (∫ σ, doubles d p z X σ ∂(freeCube β s).toMeasure) ≤ count d^2 * (C^2 * H^2) := by
  have hl : Local r X := ⟨.of_continuous hX,hd⟩
  have hi (u v : Site) := ((atCell_bounded hX p (z u)).mul
    (atCell_bounded hX p (z v))).integrable (freeCube β s)
  unfold doubles
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi u v)]
  rw [sq (count d),mul_assoc,count,← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun u hu => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  refine (Finset.sum_le_card_nsmul _ _ (C^2 * H^2) ?_).trans ?_
  · intro v hv
    obtain ⟨hvu,hv'⟩ := Finset.mem_erase.mp hv
    have ht := h.two hr hs (hz u hu) (hz v hv') (hsep u v hvu.symm)
      (hl.magnitude p) (hl.magnitude p)
    have hq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (normMoment_nonneg (β := β) r p X) hm 2) (sq_nonneg C)
    refine le_trans ?_ hq
    simpa only [atCell,QFTInfra.LatticeMaximalCorrelation.shift,Function.comp_apply,magnitude,normMoment,abs_pow,abs_abs,
      sq (∫ ω, |X ω|^p ∂(freeCube β r).toMeasure)] using ht
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
end
