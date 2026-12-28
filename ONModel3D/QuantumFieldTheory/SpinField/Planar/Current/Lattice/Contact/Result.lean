module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Integral
import NonzeroQFT.AngularVolume

/-!
# One current insertion on overlapping magnetic windows

The lattice pairing converges along the original sequence of spacings to
the integral of the limiting kernel. The exact lattice identity then
gives the Ward identity S21 (7) for the limiting insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.ContactGrid (integral_cons)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S F : LatticeFamily}
  {z : Spacing → Spacing} {γ : ℝ} {μ : FieldLaw 2} {G : Mixed} {L : Insertion}
  {a : ℕ → Spacing} {h : RealTest} {n : ℕ} {f : Fin n → SpinTest 2}

/-- Integrate the magnetic positions first at a fixed current position. -/
theorem integral_limitTerm (hL : RepresentsCurrent G L) (i : Fin 3)
    (hf : ∀ k, HasCompactSupport ⇑(f k)) (hi : Integrable (limitTerm G i h f)) :
    ∫ X, limitTerm G i h f X = ∫ p, h p * L n i f p := by
  have hm := (volume_preserving_piFinSuccAbove (n := n) (fun _ => Point 2) 0).symm
  have hc : Integrable fun q : Point 2 × Config 2 n => limitTerm G i h f (Fin.cons q.1 q.2) := by
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero'] using hm.integrable_comp_of_integrable hi
  rw [← integral_cons, Measure.volume_eq_prod, integral_prod _ hc]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [(hL n i f p hf).2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [limitTerm, Fin.cons_zero, Fin.tail_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, mul_comm (sample f l x)]
  rfl

/-- S21 (2) with bond averages of the current test. Any two of the
supports may overlap. -/
theorem tendsto_pairing (hF : IsLatticeField z F) (hb : BondBound ν z γ) (hγ : 0 ≤ γ)
    (hγ' : γ < 3 / 4) (hG : HasLatticeCorrelations ν (observable z) G)
    (hL : RepresentsCurrent G L) (ha : Vanishing a) (i : Fin 3)
    (hh : HasCompactSupport ⇑h) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    Tendsto (fun k => latticePairing ν F (a k) i h f) atTop (𝓝 (∫ p, h p * L n i f p)) := by
  obtain ⟨B, hB, hk⟩ := term_dominated (n := n) hb hγ hγ' ha i hh hf
  rw [← integral_limitTerm hL i hf (limitTerm_integrable hb hγ hγ' hG ha i hh hf)]
  simp only [pairing_eq_integral ν hF _ i hh hf]
  exact tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun k => (measurable_term (a k)).aestronglyMeasurable) hk hB
    ((ConstructiveQFT.Model.Ising3D.ScalingLimit.ae_injective_config (n + 1)).mono
      fun X hX => term_tendsto hG ha i h f hX)

/-- The bond current has the given insertion as its limit along every
vanishing sequence, without passing to a subsequence. -/
theorem isInsertionLimit (hF : IsLatticeField z F) (hb : BondBound ν z γ) (hγ : 0 ≤ γ)
    (hγ' : γ < 3 / 4) (hG : HasLatticeCorrelations ν (observable z) G)
    (hL : RepresentsCurrent G L) (hm : HasLocalMeasures L)
    (hs : ∀ n (i : Fin 3) (f : Fin n → SpinTest 2), (∀ k, HasCompactSupport ⇑(f k)) →
      ContDiff ℝ ∞ (L n i f)) (ha : Vanishing a) :
    IsInsertionLimit ν F a L :=
  ⟨hm, fun n i f hf => ⟨hs n i f hf, fun _ hh =>
    tendsto_pairing hF hb hγ hγ' hG hL ha i hh hf⟩⟩

/-- The form used for the normalized raw field. -/
theorem raw_isInsertionLimit (hS : IsRawField S) (hb : BondBound ν z γ) (hγ : 0 ≤ γ)
    (hγ' : γ < 3 / 4) (hG : HasLatticeCorrelations ν (observable z) G)
    (hL : RepresentsCurrent G L) (hm : HasLocalMeasures L)
    (hs : ∀ n (i : Fin 3) (f : Fin n → SpinTest 2), (∀ k, HasCompactSupport ⇑(f k)) →
      ContDiff ℝ ∞ (L n i f)) (a : ℕ → Spacing) (ha : Vanishing a) :
    IsInsertionLimit ν (fun h σ => (z h).val • S h σ) a L :=
  isInsertionLimit (lattice_scaled hS z) hb hγ hγ' hG hL hm hs ha

/-- S21 (7). Convergence of the magnetic moments is the only further input. -/
theorem unitWard_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hμ : HasFieldLimit atBot (law ν S z) μ) (ha : Vanishing a)
    (hl : IsInsertionLimit ν (fun h σ => (z h).val • S h σ) a L) : UnitWard μ L := by
  intro n f hf ξ hξ
  have hF := lattice_scaled hS z
  have hw (k : Fin n) : Tendsto (fun j => ∫ σ, ∏ m, ((z (a j)).val • S (a j) σ) (varied ξ f k m)
      ∂ν.toMeasure) atTop (𝓝 (mixedMoment μ (varied ξ f k))) := by
    refine ((hμ.2 n (varied ξ f k)).2.2.comp (vanishing_atBot ha)).congr fun j => ?_
    have hc : Continuous fun φ : Field 2 => ∏ m, φ (varied ξ f k m) :=
      continuous_finsetProd _ fun m _ => continuous_eval_const _
    change mixedMoment (law ν S z (a j)) (varied ξ f k) = _
    rw [mixedMoment, law, ProbabilityMeasure.toMeasure_map,
      integral_map (hF (a j)).1.aemeasurable hc.aestronglyMeasurable]
  have hr := tendsto_finsetSum Finset.univ fun k _ => hw k
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (hl.2 n i f hf).2 (gradient ξ i) (gradient_compact hξ i)
  exact tendsto_nhds_unique ht (hr.congr fun j => (free_ward hν hF (a j) hξ hf).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
