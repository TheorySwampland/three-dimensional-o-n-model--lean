module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Power
public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Linear
import Mathlib.Tactic

/-! The real part of each fixed truncation is an actual linear
perturbation. Its bound per lattice coordinate is uniform in width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter MeasureTheory
open Shape (Box Frequency fundamental residue phase reading widths)
open Mehler (Label)
open Reading (Pair Full)
open scoped ComplexConjugate Topology InnerProductSpace
variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} [NeZero M] {β ρ m A δ t : ℝ}
open Shape (mode ensemble spectrum)
open Excess (lower)

def coefficient (m A : ℝ) (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) (j : ℤ)
    (x : Box L M) :=
  (symbol m A r M c i v j * conj (phase L M (j,spatial v) x)).re /
    Real.sqrt M / (L.val * Real.sqrt (Shape.volume L M))

def grid (m A : ℝ) (r M : ℕ) [NeZero M] (c : Full N S) (B : Finset ℤ) (L : ℕ+)
    (i : Fin N) (x : Box L M) := ∑ v : Slot S, ∑ j ∈ B, coefficient m A r c i v j x

private theorem orient_re (v : Slot S) (z : ℂ) : (orient v z).re = z.re := by
  unfold orient
  split <;> simp

theorem term_linear (m A : ℝ) (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) (j : ℤ)
    (σ : Box L M → Spin N) :
    (term m A r c i v j σ).re = ∑ x, coefficient m A r c i v j x * (σ x).val i := by
  simp only [term,orient_re,level,reading,Shape.fourier_eq,map_div₀,Complex.conj_ofReal,
    map_sum,map_mul,← mul_div_assoc,Finset.mul_sum,Finset.sum_div,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.re_ofReal_mul,coefficient]
  ring

theorem grid_linear (m A : ℝ) (r : ℕ) (c : Full N S) (B : Finset ℤ)
    (σ : Box L M → Spin N) :
    Cone.linear (grid m A r M c B L) σ = (packet m A r c B σ).re := by
  simp only [Cone.linear,grid,Finset.sum_mul,packet,Complex.re_sum,term_linear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem grid_bound (m A : ℝ) (r M : ℕ) [NeZero M] (c : Full N S) (B : Finset ℤ) :
    ∃ C > (0:ℝ), ∀ L i x, |grid m A r M c B L i x| ≤ C / (L.val * Real.sqrt (Shape.volume L M)) := by
  let cost (i : Fin N) := ∑ v : Slot S, ∑ j ∈ B, ‖symbol m A r M c i v j‖ / Real.sqrt M
  have h₀ (i : Fin N) : 0 ≤ cost i := by unfold cost; positivity
  have h₁ : 0 ≤ ∑ i, cost i := Finset.sum_nonneg fun i _ => h₀ i
  refine ⟨(∑ i, cost i) + 1, by positivity,fun L i x => ?_⟩
  have hi : cost i ≤ (∑ i, cost i) + 1 :=
    (Finset.single_le_sum (fun i _ => h₀ i) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (div_le_div_of_nonneg_right hi (by positivity))
  unfold cost grid
  simp only [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun v _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [coefficient,abs_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ (L.val:ℝ) * Real.sqrt (Shape.volume L M) by positivity)]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (by positivity)
  exact (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul,Complex.norm_conj,Shape.phase_norm,mul_one])

theorem grid_mean (h : Fits L S) {B : Finset ℤ} (hB : B ⊆ times L M)
    (β ρ m A t : ℝ) (r : ℕ) (c : Full N S) :
    (∫ σ, Cone.linear (grid m A r M c B L) σ ∂ensemble N L β ρ m M t) = 0 := by
  simp_rw [grid_linear]
  have hi : Integrable (packet m A r c B) (ensemble N L β ρ m M t) :=
    (continuous_packet ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (integral_re hi).trans (by rw [packet_mean h hB]; rfl)

theorem grid_square (h : Fits L S) {B : Finset ℤ} (hB : B ⊆ times L M) (hs : Symmetric B)
    (β A δ : ℝ) (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ) (c : Full N S) :
    (∫ σ, Cone.linear (grid m A r M c B L) σ ^ 2 ∂ensemble N L β ρ m M (lower δ L)) =
      power β ρ m A δ r M c L B := by
  rw [← packet_square h hB β A δ hρ hm r c]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [grid_linear]
  have he : ((packet m A r c B σ).re : ℂ) = packet m A r c B σ :=
    Complex.conj_eq_iff_re.mp (packet_real m A r c hs σ)
  exact (sq_abs _).symm.trans (by rw [← Real.norm_eq_abs,← Complex.norm_real,he])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
end
