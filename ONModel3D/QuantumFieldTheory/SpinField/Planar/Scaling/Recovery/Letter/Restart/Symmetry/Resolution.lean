module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Stable

/-! Choose the terminal tolerance before fixing a particular
quantizer. Every sufficiently fine product plan is admissible, so a
symmetric height net and a shifted Gaussian grid may be used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open MeasureTheory StatisticalMechanics Filter NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
open Piece (Row Heights)
open Letter.Window (Near)
open Layer.Band (domain)
open Change (free factor)
open Metric
local notation "Ω" => SpinConfiguration 2

section Uniform

variable {U E I : Type} [NormedAddCommGroup U] [MeasurableSpace U]
    [MetricSpace E] [MeasurableSpace E] [ProperSpace U] [BorelSpace U]
    [CompactSpace E] [BorelSpace E] [Fintype I] [DecidableEq I]
    {F : U → E → I × Fin 2 → ℝ} {K δ ε : ℝ}

omit [MeasurableSpace U] [BorelSpace U] in
theorem resolution (hF : Continuous (Function.uncurry F)) (M : ℝ) (hd : 0 < δ) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {π : Measure E} [IsProbabilityMeasure π] (P : Plan H π), P.Accurate R d →
        ∀ u : Near → U, ‖u‖ ≤ M → Letter.Window.loss P F u ≤ δ := by
  let B := ↥(closedBall (0 : Near → U) M)
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : B → (Near → E) → (Near × I) × Fin 2 → ℝ := fun u => Letter.Window.profile F u.val
  have hg : Continuous (Function.uncurry G) :=
    (Letter.Window.profile_continuous hF).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd)
  obtain ⟨R,d,hR,hd',h⟩ := Quantize.uniform hg hd
  refine ⟨R,d,hR,hd',?_⟩
  intro H _ _ _ π _ P hp u hu
  exact h ((P.power Near).partition ((Near × I) × Fin 2))
    (hp.power Near).close ⟨u,mem_closedBall.mpr (by rwa [dist_zero_right])⟩

theorem accurate (hF : Continuous (Function.uncurry F)) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ R d : ℝ, 0 < R ∧ 0 < d ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        {π : Measure E} [IsProbabilityMeasure π] (P : Plan H π), P.Accurate R d →
        ∀ {c : Site} {L n : ℕ} (X : Window U c L), 4 ≤ n →
          (∀ v ∈ domain n, X.Moment v K) →
          (∀ v ∈ domain n, X.Trial π hF.measurable v (ε / 2 / Block.pinCost)) →
          (X.sensor P hF.measurable).Small n (domain n) ε := by
  let a := ε / 2 / factor
  have hf := Change.factor_pos
  have hb := Block.pinCost_pos
  have ha : 0 < a := by unfold a; positivity
  let r := (2 * K + 1) / (a / 2)
  have hr : 0 < r := by unfold r; positivity
  have hs : a / 2 + 2 / r * K ≤ a := by
    have hu : 2 / r * K ≤ a/2 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hr]
      unfold r
      rw [mul_div_cancel₀ _ (half_pos ha).ne']
      exact le_add_of_nonneg_right zero_le_one
    exact (add_le_add le_rfl hu).trans_eq (add_halves a)
  obtain ⟨R,d,hR,hd,hp⟩ := resolution hF r (half_pos ha)
  refine ⟨R,d,hR,hd,?_⟩
  intro H _ _ _ π _ P hP c L n X hn hm hg v hv
  have he := (X.mean_loss P hF.measurable hr (half_pos ha).le (hp P hP) (hm v hv)).trans hs
  refine (X.estimate hF.measurable P hn hv (by positivity) (hg v hv) he).trans_eq ?_
  unfold a
  rw [mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ hf.ne',add_halves]

end Uniform

variable {ν : ProbabilityMeasure Ω} {η K ε : ℝ}

theorem calibrate (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (m R d δ : ℝ),
      0 < q ∧ 0 < r ∧ 0 < m ∧ 0 < R ∧ 0 < d ∧ 0 < δ ∧
      ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
        (P : Plan H (volume : Measure (Heights q))), P.Accurate R d →
        ∀ᶠ L : ℕ in atTop, ∀ (c : Site) (n : ℕ), 4 ≤ n →
        ∀ Q : Sensor (P.Alphabet (Row q r × Fin 2)) c L,
          Q.Close ((Piece.window ν c L q r).sensor P (Piece.continuous_table q r m).measurable)
            (domain n) δ → Q.Small n (domain n) ε := by
  have hp := Block.pinCost_pos
  obtain ⟨q,r,m,hq,hr,hm,h⟩ := Letter.White.trial hν ht hη hK hg hA
    (show 0 < ε / 2 / 2 / Block.pinCost by positivity)
  obtain ⟨R,d,hR,hd,hp⟩ := accurate (Piece.continuous_table q r m)
    (Piece.bound_nonneg q r) (half_pos hε)
  obtain ⟨δ,hδ,hq'⟩ := Sensor.stable hε
  refine ⟨q,r,m,R,d,δ,hq,hr,hm,hR,hd,hδ,?_⟩
  intro H _ _ _ P hP
  filter_upwards [h] with L hL c n hn Q hQ
  exact hq' hQ (hp P hP (Piece.window ν c L q r) hn
    (fun v _ => Piece.moment hν c L q r v) (fun v _ => hL c v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
