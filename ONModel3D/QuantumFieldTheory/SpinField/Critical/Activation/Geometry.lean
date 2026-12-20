module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Even periodic chart for the comparison in resample.md (3).
Take windows in box n, update box (2n+1), and retain one additional
layer before quotienting. The neighborhood inclusion uses the same
incident-bond estimate as OrderedPhase.StencilWindow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Filter
open Pressure

variable {N : ℕ+} {i j : Fin N}

abbrev Cell (n : ℕ) := Fin 3 → ZMod (4*n+6)

def quotient (n : ℕ) : Site →+ Cell n where
  toFun x i := (x i : ZMod (4*n+6))
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem cell_card (n : ℕ) : Fintype.card (Cell n) = (4*n+6)^3 := by
  change Fintype.card (Fin 3 → ZMod (4*n+6)) = _
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem quotient_inj (n : ℕ) : Set.InjOn (quotient n) (box (2*n+1+1) : Set Site) := by
  intro x hx y hy he
  funext i
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (4*n+6)).mp (congrFun he i)
  have hx' := (box_mem_iff _ _).mp hx i
  have hy' := (box_mem_iff _ _).mp hy i
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))).symm

theorem neighborhood_box (r : ℕ) : neighborhood (box r) ⊆ box (r+1) := by
  refine Finset.union_subset (box_succ r) (Finset.union_subset ?_ ?_)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (incident_subset r he)).1
  · intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    rcases mem_incident.mp he with hs | ht
    · exact (step_mem_box_succ hs e.2).1
    · exact box_succ r ht

theorem quotient_neighborhood (n : ℕ) :
    Set.InjOn (quotient n) (neighborhood (box (2*n+1)) : Set Site) :=
  (quotient_inj n).mono (neighborhood_box _)

theorem quotient_windows (n : ℕ) : Set.InjOn (quotient n) (box n : Set Site) := by
  apply (quotient_inj n).mono
  intro x hx
  apply (box_mem_iff _ _).mpr
  intro i
  have := (box_mem_iff _ _).mp hx i
  omega

theorem quotient_eventual (S : Finset Site) :
    ∀ᶠ n in atTop, Set.InjOn (quotient n) (S : Set Site) := by
  filter_upwards [eventually_subset_box S] with n hn
  exact (quotient_windows n).mono hn

theorem windows_eventual {k : ℕ} (p : Fin k → Slot i j) :
    ∀ᶠ n in atTop, ∀ a ∈ box n, ∀ t : Fin k, a + (p t).1 ∈ box (2*n+1) := by
  filter_upwards [eventually_subset_box (Finset.univ.image fun t => (p t).1)] with n hn a ha t
  exact box_succ _ (add_mem_double_box ha (hn (Finset.mem_image_of_mem _ (Finset.mem_univ t))))

theorem volume_le (n : ℕ) :
    (Fintype.card (Cell n) : ℝ) ≤ 216 * (box n).card := by
  rw [cell_card,box_card]
  push_cast
  have h : 4*(n:ℝ)+6 ≤ 6*(2*n+1) := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  exact (pow_le_pow_left₀ (by positivity) h 3).trans_eq (by ring)

theorem surface_le {n : ℕ} (hn : 1 ≤ n) :
    ((box (2*n+1) \ box (2*n)).card : ℝ) ≤ 700 * (n:ℝ)^2 := by
  rw [Finset.card_sdiff_of_subset (box_succ _),Nat.cast_sub (Finset.card_le_card (box_succ _)),
    box_card,box_card]
  push_cast
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [h,sq_nonneg ((n:ℝ)-1)]

theorem complement_le {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (Cell n) : ℝ) - (box (2*n+1)).card ≤ 700 * (n:ℝ)^2 := by
  rw [cell_card,box_card]
  push_cast
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [h,sq_nonneg ((n:ℝ)-1)]

theorem window_volume_lower {m : ℕ} (hm : 0 < m) :
    ((↑(m^2 : ℕ) : ℝ))^2 ≤ (1/(m:ℝ))^2 * (box (m^2)).card := by
  have hv : (((m^2 : ℕ) : ℝ))^3 ≤ (box (m^2)).card := by exact_mod_cast cube_le_card_box (m^2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  have hx : 0 < (m:ℝ) := by exact_mod_cast hm
  push_cast
  field_simp
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
