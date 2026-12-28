module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Interior

/-! A square in the enlarged box pays for every close pair. Averaging
over the centre avoids any stationarity requirement on the marked
representation, including at the periodic seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open Filter MeasureTheory NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube project)
open StatisticalMechanics.PhaseDiagram.Decay.Radial (card_box)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

namespace Law

variable {V : Type} (D : Law V)

def pair (x y : V) := ∫ ω, (D.sample ω).site x * (D.sample ω).site y ∂D.μ

theorem pair_nonneg (x y : V) : 0 ≤ D.pair x y :=
  integral_nonneg fun ω => mul_nonneg ((D.sample ω).site_nonneg x) ((D.sample ω).site_nonneg y)

theorem integrable_pair (x y : V) :
    Integrable (fun ω => (D.sample ω).site x * (D.sample ω).site y) D.μ := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg ((D.sample ω).site_nonneg x)
    ((D.sample ω).site_nonneg y))]
  exact (mul_le_of_le_one_right ((D.sample ω).site_nonneg x)
    ((D.sample ω).site_le y)).trans ((D.sample ω).site_le x)

theorem expand (π : Site → V) (F : Finset Site) :
    D.moment π F 2 = ∑ x ∈ F, ∑ y ∈ F, D.pair (π x) (π y) := by
  simp only [moment,Pattern.region,sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => D.integrable_pair _ _)]
  rw [Finset.sum_comm (s := F) (t := F) (f := fun x y => D.pair (π x) (π y))]
  exact Finset.sum_congr rfl fun x _ => integral_finsetSum F fun y _ => D.integrable_pair (π y) (π x)

variable [Fintype V] [AddCommGroup V]

def close (π : Site →+ V) (s : ℕ) :=
  ∑ z, ∑ x ∈ box s, D.pair z (z + π x)

private theorem add_mem {s : ℕ} {x y : Site} (hx : x ∈ box s) (hy : y ∈ box s) :
    x+y ∈ box (2*s) := by
  rw [box_mem_iff]
  intro a
  have h₁ := (box_mem_iff _ _).mp hx a
  have h₂ := (box_mem_iff _ _).mp hy a
  rw [Pi.add_apply]
  omega

omit [Fintype V] in
private theorem close_cell (π : Site →+ V) (s : ℕ) (z : V) :
    (∑ y ∈ box s, ∑ x ∈ box s, D.pair (z + π y) (z + π y + π x)) ≤
      D.moment (fun x => z + π x) (box (2*s)) 2 := by
  rw [expand]
  have hb : box s ⊆ box (2*s) := fun y hy => by
    rw [box_mem_iff]
    intro a
    have h := (box_mem_iff y _).mp hy a
    omega
  refine le_trans (Finset.sum_le_sum fun y hy => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    hb (fun _ _ _ => Finset.sum_nonneg fun _ _ => D.pair_nonneg _ _))
  let g (u : Site) := D.pair (z + π y) (z + π u)
  have ht : (box s).image (y + ·) ⊆ box (2*s) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact add_mem hy hx
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := g) ht
    (fun _ _ _ => D.pair_nonneg _ _)
  rw [Finset.sum_image (fun _ _ _ _ e => add_left_cancel e)] at he
  simpa only [g,map_add,add_assoc] using he

theorem close_bound (π : Site →+ V) (s : ℕ) {M : ℝ}
    (hM : ∀ z : V, D.moment (fun x => z + π x) (box (2*s)) 2 ≤ M) :
    ((box s).card:ℝ) * D.close π s ≤ Fintype.card V * M := by
  have ht := Finset.sum_le_card_nsmul Finset.univ _ M
    (fun z _ => (D.close_cell π s z).trans (hM z))
  rw [Finset.sum_comm,nsmul_eq_mul,Finset.card_univ] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun y _ =>
    (Equiv.sum_comp (Equiv.addRight (π y)) (fun z => ∑ x ∈ box s, D.pair z (z + π x))).symm

end Law

variable {ν : State} {δ A : ℝ}

theorem local_meeting (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      ∀ᶠ L : Side in atTop, ∀ D : Law (Cube L), D.dominates (rotor L hh.le) m →
        D.close (project L) (2^j) ≤ Fintype.card (Cube L) *
          (C * ((↑((2:ℕ)^j):ℝ)^3 * amplitude ν (2^j)^4)) := by
  obtain ⟨m,hm,hm',a,K,ha,hK,hl⟩ := local_second hν hδ hA hy
  obtain ⟨B,hB,hb⟩ := charge_volume hν hδ hA
  refine ⟨m,hm,hm',a,K*B^2,ha,by positivity,fun j h hh hu => ?_⟩
  let s := (2:ℕ)^j
  have hs : 1 ≤ s := one_le_pow₀ one_le_two
  have hv : (s:ℝ)^3 ≤ ((box s).card:ℝ) := by
    rw [card_box]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) s]) 3
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht := pow_le_pow_left₀ (Charge.mass_pos hν s).le (hb s hs (hy j)) 2
  filter_upwards [hl j h hh hu] with L hL D hD
  apply le_of_mul_le_mul_left _ ((pow_pos hs' 3).trans_le hv)
  refine (D.close_bound (project L) s (hL D hD)).trans ?_
  rw [mul_left_comm ((box s).card:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left ht hK.le).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hv (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
