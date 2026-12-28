module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import NonzeroQFT.AngularVolume

/-!
# Strong convergence of the lattice current

The lattice bound controls the cell densities for every choice of cell
representatives. Together with convergence at distinct positions this
gives S21 (1) for the nearest-neighbor current.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open PointSplitting (StrongLimit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {γ : ℝ}
  {G : Mixed} {a : ℕ → Spacing} {n : ℕ}

theorem vanishing_atBot (ha : Vanishing a) : Tendsto a atTop atBot :=
  Ratio.tendsto_atBot_of_vanishing ha

/-- The lattice bound holds at all positions for any representatives
within one spacing. -/
theorem correlation_dominated (hb : BondBound ν z γ) (hγ : 0 ≤ γ) (ha : Vanishing a) (i : Fin 3)
    (l : Fin n → Fin 2) {c : ℕ → Config 2 (n + 1) → Fin (n + 1) → Site}
    (hc : ∀ k X j, ‖position (a k) (c k X j) - X j‖ ≤ (a k).val) :
    Dominated (exponent γ n) fun k X =>
      latticeCorrelation ν (observable z) (a k) (slots i l) (c k X) := by
  have h0 (j : Fin (n + 1)) : 0 ≤ exponent γ n j := by
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [exponent, hγ]
  intro R
  obtain ⟨C, hC⟩ := hb n i l (R + 1)
  refine ⟨|C| * 3 ^ (∑ j, exponent γ n j), ?_⟩
  filter_upwards [(vanishing_atBot ha).eventually hC, ha.eventually (gt_mem_nhds one_pos)]
    with k hk hk1 X hX hi
  have hp (j : Fin (n + 1)) : ‖position (a k) (c k X j)‖ ≤ R + 1 := by
    have ht := norm_le_norm_sub_add (position (a k) (c k X j)) (X j)
    linarith [hc k X j, (norm_le_pi_norm X j).trans hX]
  have hn := coarse_nonneg (a k).property.le (exponent γ n) (position (a k) ∘ c k X)
  refine (hk (c k X) hp).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hn).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  refine (coarse_shift (a k).property h0 fun j => hc k X j).trans ?_
  exact mul_le_mul_of_nonneg_left (coarse_le_weight (a k).property.le h0 hi)
    (Real.rpow_nonneg three_pos.le _)

theorem measurable_correlation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (a : Spacing) (l : Fin n → Label) :
    Measurable fun X : Config 2 n =>
      latticeCorrelation ν (observable z) a l (Collision.cell a ∘ X) :=
  (measurable_of_countable (latticeCorrelation ν (observable z) a l)).comp (measurable_cells a)

/-- Only the undifferentiated limit at one configuration is used here. -/
theorem correlation_tendsto (hG : HasLatticeCorrelations ν (observable z) G) (ha : Vanishing a)
    (l : Fin n → Label) {X : Config 2 n} (hX : Function.Injective X) :
    Tendsto (fun k => latticeCorrelation ν (observable z) (a k) l (Collision.cell (a k) ∘ X))
      atTop (𝓝 (G n l X)) := by
  have h := hG n l [] {X} isCompact_singleton fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact hX
  exact (h.tendsto_at (Set.mem_singleton X)).comp (vanishing_atBot ha)

theorem limit_measurable (hG : HasLatticeCorrelations ν (observable z) G) (ha : Vanishing a)
    (l : Fin n → Label) : AEStronglyMeasurable (G n l) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (measurable_correlation ν z (a k) l).aestronglyMeasurable)
    ((ae_injective_config n).mono fun _ hX => correlation_tendsto hG ha l hX)

/-- The continuum kernel inherits the bound without the lattice spacing. -/
theorem limit_dominated (hb : BondBound ν z γ) (hγ : 0 ≤ γ)
    (hG : HasLatticeCorrelations ν (observable z) G) (ha : Vanishing a) (i : Fin 3)
    (l : Fin n → Fin 2) :
    Dominated (exponent γ n) fun _ => G (n + 1) (slots i l) := by
  intro R
  obtain ⟨C, hC⟩ := correlation_dominated hb hγ ha i l
    (c := fun k X => Collision.cell (a k) ∘ X) (fun k X j => position_cell (a k) (X j)) R
  refine ⟨C, Eventually.of_forall fun _ X hX hi => ?_⟩
  exact le_of_tendsto (correlation_tendsto hG ha (slots i l) hi).abs
    (hC.mono fun k hk => hk X hX hi)

/-- S21 (1) for one positive bond, with coincident positions included. -/
theorem cell_strongLimit (hb : BondBound ν z γ) (hγ : 0 ≤ γ) (hγ' : γ < 3 / 4)
    (hG : HasLatticeCorrelations ν (observable z) G) (ha : Vanishing a) (i : Fin 3)
    (l : Fin n → Fin 2) :
    StrongLimit (fun k X => latticeCorrelation ν (observable z) (a k) (slots i l)
      (Collision.cell (a k) ∘ X)) (fun _ => G (n + 1) (slots i l)) := by
  refine strongLimit_of_dominated (subcritical_exponent hγ hγ' n)
    (fun k => (measurable_correlation ν z (a k) _).aestronglyMeasurable)
    (fun _ => limit_measurable hG ha _)
    (correlation_dominated hb hγ ha i l fun k X j => position_cell (a k) (X j))
    (limit_dominated hb hγ hG ha i l) fun X hX => ?_
  simpa only [sub_self] using (correlation_tendsto hG ha (slots i l) hX).sub_const
    (G (n + 1) (slots i l) X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
