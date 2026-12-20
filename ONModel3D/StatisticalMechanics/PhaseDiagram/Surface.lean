module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading

/-! The outgoing bonds of a smaller cube are unaffected by the exterior.
All remaining incident bonds form a surface order error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Pressure

variable {N : ℕ+} {β γ : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def core (r : ℕ) : Finset LatticeBond := box r ×ˢ Finset.univ

def shell (r : ℕ) : Finset LatticeBond := incidentBonds (box (r+1)) \ core r

theorem box_card (r : ℕ) : (box r).card = (2*r+1)^3 := by
  have h : ((r:ℤ)+1-(-↑r)).toNat = 2*r+1 := by omega
  simp only [box,Fintype.card_piFinset,Int.card_Icc,h,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem core_card (r : ℕ) : (core r).card = (2*r+1)^3 * 3 := by
  rw [core,Finset.card_product,Finset.card_univ,Fintype.card_fin,box_card]

theorem box_mem_iff (x : Site) (r : ℕ) :
    x ∈ box r ↔ ∀ j, -(r : ℤ) ≤ x j ∧ x j ≤ r := by
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]

theorem box_succ (r : ℕ) : box r ⊆ box (r+1) := by
  intro x hx
  rw [box_mem_iff] at hx ⊢
  intro i
  have := hx i
  omega

theorem step_mem_box_succ {r : ℕ} {x : Site} (hx : x ∈ box r) (i : Fin 3) :
    x + Pi.single i 1 ∈ box (r+1) ∧ x - Pi.single i 1 ∈ box (r+1) := by
  rw [box_mem_iff] at hx
  simp only [box_mem_iff,Pi.add_apply,Pi.sub_apply,Pi.single_apply]
  constructor <;> intro j <;> have := hx j <;> split <;> omega

theorem core_subset (r : ℕ) : core r ⊆ incidentBonds (box (r+1)) :=
  fun _ he => mem_incident.mpr (.inl (box_succ r (Finset.mem_product.mp he).1))

theorem incident_subset (r : ℕ) : incidentBonds (box r) ⊆ core (r+1) := by
  intro e he
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
  rcases mem_incident.mp he with h | h
  · exact box_succ r h
  · simpa [target] using (step_mem_box_succ h e.2).2

theorem shell_card_le (r : ℕ) : ((shell r).card : ℝ) ≤ 372 * (2*(r:ℝ)+1)^2 := by
  have h := Finset.card_le_card (incident_subset (r+1))
  have he := Finset.card_le_card (core_subset r)
  rw [core_card] at h he
  rw [shell,Finset.card_sdiff_of_subset (core_subset r),core_card,Nat.cast_sub he]
  have hh : ((incidentBonds (box (r+1))).card : ℝ) ≤ (2*((r:ℝ)+1+1)+1)^3 * 3 := by
    exact_mod_cast h
  push_cast
  linarith only [hh,Nat.cast_nonneg (α := ℝ) r,sq_nonneg (r:ℝ)]

def energy (N : ℕ+) (S : Finset LatticeBond) : C(SpinConfiguration N,ℝ) :=
  bondSum N S (fun _ => 1)

theorem energy_apply (S : Finset LatticeBond) (σ : SpinConfiguration N) :
    energy N S σ = ∑ e ∈ S, bondValue N e σ := by
  simp only [energy,bondSum_apply,one_mul]

theorem readings_energy (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Finset LatticeBond) :
    readings μ (energy N S) = ∑ e ∈ S, readings μ (bondValue N e) := by
  simp only [readings,energy_apply]
  exact integral_finsetSum S fun e _ =>
    (bondValue N e).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem abs_energy_le (S : Finset LatticeBond) (σ : SpinConfiguration N) :
    |energy N S σ| ≤ S.card := by
  rw [energy_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul S (fun e => |bondValue N e σ|) 1
    (fun e _ => abs_bondValue_le e σ)

theorem energy_core_eq (r : ℕ) (σ τ : SpinConfiguration N) (η : Pattern N (box (r+1))) :
    energy N (core r) (fillRegion (box (r+1)) σ η) =
      energy N (core r) (fillRegion (box (r+1)) τ η) := by
  rw [energy_apply,energy_apply]
  apply Finset.sum_congr rfl
  intro e he
  have hx := (Finset.mem_product.mp he).1
  have hy : target e ∈ box (r+1) := (step_mem_box_succ hx e.2).1
  simp only [bondValue_apply,fillRegion,dite_eq_left (box_succ r hx),dite_eq_left hy]

theorem energy_split (r : ℕ) (σ : SpinConfiguration N) :
    energy N (incidentBonds (box (r+1))) σ =
      energy N (shell r) σ + energy N (core r) σ := by
  simp only [energy_apply,shell,Finset.sum_sdiff (core_subset r)]

theorem readings_core (ht : IsTranslationInvariant μ) (r : ℕ) :
    readings μ (energy N (core r)) = (2*(r:ℝ)+1)^3 * meanBondSum μ := by
  rw [readings_energy,core,Finset.sum_product]
  simp only [← meanBondSum_eq ht,Finset.sum_const,box_card,nsmul_eq_mul]
  push_cast
  rfl

theorem readings_shell (ht : IsTranslationInvariant μ) (r : ℕ) :
    |readings μ (energy N (incidentBonds (box (r+1)))) -
      (2*(r:ℝ)+1)^3 * meanBondSum μ| ≤ ((shell r).card : ℝ) := by
  rw [← readings_core ht,readings_energy,readings_energy,← Finset.sum_sdiff_eq_sub (core_subset r),
    ← readings_energy,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ((shell r).card:ℝ)) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun σ => by
    rw [Real.norm_eq_abs]
    exact abs_energy_le _ _

end Pressure

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
