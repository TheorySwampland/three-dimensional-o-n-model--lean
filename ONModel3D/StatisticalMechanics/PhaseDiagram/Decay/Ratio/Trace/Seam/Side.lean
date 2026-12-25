module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Sign

/-! The table of one side of a seam, plateau/seamfield.md (1), (2). The spins of the
sites are read from a finite system, the record of the seam enters as background labels
and as a field in the energy. The table has the signs of its net charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MvPolynomial Product
open Duration (Window window)
open StatisticalMechanics.LeeYang (Admits mean)
open LayerBridge.Capacity (mean_const_mul mean_add mean_const)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] {N : ℕ+} {i j : Fin N} {H : (I → Spin N) → ℝ}
  {hij : i ≠ j} {ρ : Site → I} {c : ℝ} {P M : Multiset (I → ℝ)}

/-- The one-sided means of the monomials with the background labels `P`, `M`. -/
def sided (i j : Fin N) (H : (I → Spin N) → ℝ) (ρ : Site → I) (c : ℝ)
    (P M : Multiset (I → ℝ)) : Table :=
  fun m => c * mean H fun σ => (observe i j (σ ∘ ρ) (monomial m 1) * labels i j P M σ).re

omit [Fintype I] in
theorem continuous_side (i j : Fin N) (ρ : Site → I) (W : Word) :
    Continuous fun σ : I → Spin N => observe i j (σ ∘ ρ) W :=
  (continuous_observe i j W).comp (continuous_pi fun x => continuous_apply (ρ x))

theorem read_sided (hH : Continuous H) (W : Word) : read (sided i j H ρ c P M) W =
    c * mean H fun σ => (observe i j (σ ∘ ρ) W * labels i j P M σ).re := by
  have hc (W : Word) : Continuous fun σ : I → Spin N =>
      (observe i j (σ ∘ ρ) W * labels i j P M σ).re :=
    Complex.continuous_re.comp ((continuous_side i j ρ W).mul (continuous_labels i j P M))
  let L : Word →ₗ[ℝ] ℝ :=
    { toFun := fun W => c * mean H fun σ => (observe i j (σ ∘ ρ) W * labels i j P M σ).re
      map_add' := fun V W => by
        rw [← mul_add, ← mean_add _ (hc V) (hc W) hH]
        simp only [map_add, add_mul, Complex.add_re]
      map_smul' := fun r W => by
        simp only [map_smul, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, mean_const_mul,
          RingHom.id_apply, smul_eq_mul, mul_left_comm c] }
  have h : read (sided i j H ρ c P M) = L := by
    refine (basisMonomials (Site × Bool) ℝ).ext fun m => ?_
    rw [coe_basisMonomials, read_monomial]
    rfl
  exact LinearMap.congr_fun h W

/-- The image of a window on the finite system. -/
def carry (ρ : Site → I) (w : Window) : I → ℝ := ⇑(w.mapDomain ρ)

omit [Fintype I] in
theorem carry_nonneg (ρ : Site → I) {w : Window} (hw : 0 ≤ w) : 0 ≤ carry ρ w := by
  classical
  intro x
  rw [carry, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finset.sum_nonneg fun y _ => ?_
  beta_reduce
  rw [Finsupp.single_apply]
  split_ifs
  exacts [hw y, le_rfl]

theorem value_carry (ρ : Site → I) (w : Window) (σ : I → Spin N) :
    value i j (carry ρ w) σ = window i j w (σ ∘ ρ) := by
  have h1 : value i j (carry ρ w) σ = (w.mapDomain ρ).sum fun x a => (a : ℂ) * coord i j (σ x) :=
    (Finsupp.sum_fintype (w.mapDomain ρ) (fun x a => (a : ℂ) * coord i j (σ x)) (by simp)).symm
  rw [h1, Finsupp.sum_mapDomain_index (by simp) fun x a b => by push_cast; ring]
  rfl

/-- The reading of a word of windows. -/
theorem read_word (hH : Continuous H) (p q D : Window) (k l n : ℕ) :
    read (sided i j H ρ c P M) (leg p ^ k * anti D ^ n * leg q ^ l) = c * moment i j H
      (Multiset.replicate k (carry ρ p) + (Multiset.replicate l (carry ρ q) + P))
      (Multiset.replicate n (carry ρ D) + M) := by
  rw [read_sided hH, moment]
  refine congrArg (fun F => c * mean H F) (funext fun σ => congrArg Complex.re ?_)
  simp only [map_mul, map_pow, observe_leg, observe_anti, labels, Multiset.map_add,
    Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, value_carry]
  ring

/-- A stable system whose neutral moments of sites are positive. -/
structure IsSystem [DecidableEq I] (hij : i ≠ j) (H : (I → Spin N) → ℝ) : Prop where
  admits : Admits i H
  turned : IsTurned hij H
  positive : ∀ P M : Multiset I, P.card = M.card →
    0 < moment i j H (P.map fun x => Pi.single x 1) (M.map fun x => Pi.single x 1)

variable [DecidableEq I]

/-- The labels at the sites. -/
def points (P : Multiset I) : Multiset (I → ℝ) := P.map fun x => Pi.single x 1

omit [Fintype I] in
theorem points_nonneg (P : Multiset I) : ∀ f ∈ points P, 0 ≤ f := by
  intro f hf
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hf
  exact Pi.single_nonneg.mpr zero_le_one

omit [Fintype I] in
theorem carry_single (ρ : Site → I) (x : Site) :
    carry ρ (Finsupp.single x 1) = Pi.single (ρ x) 1 := by
  funext y
  simp [carry, Finsupp.mapDomain_single, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem leg_single (x : Site) : leg (Finsupp.single x 1) = X (x, false) := by simp [leg]

theorem IsSystem.site_pos (h : IsSystem hij H) (hc : 0 < c) {P M : Multiset I}
    (hn : M.card = P.card + 1) (x : Site) :
    0 < read (sided i j H ρ c (points P) (points M)) (X (x, false)) := by
  have hw := read_word (i := i) (j := j) (ρ := ρ) (c := c) (P := points P) (M := points M)
    h.turned.continuous (Finsupp.single x 1) 0 0 1 0 0
  simp only [pow_one, pow_zero, mul_one, leg_single, Multiset.replicate_zero, zero_add,
    Multiset.replicate_one, carry_single] at hw
  rw [hw]
  refine mul_pos hc ((h.positive (ρ x ::ₘ P) M (by simp [hn])).trans_eq ?_)
  rw [Multiset.map_cons]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
