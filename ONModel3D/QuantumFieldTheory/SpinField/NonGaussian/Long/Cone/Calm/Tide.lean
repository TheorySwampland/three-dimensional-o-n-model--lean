module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Stage

/-! The readings which bound one layer, on the complete path to the panel and with the clocks of a
prefix. Each of them is a constant times its unit times the inflow of the start, and the tuples
which are not separated gain a power of the relative size of the cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine)
open Relative.Probe (base)
open Qualification (amplitude amplitude_pos)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

theorem onSet_panel (S : Arrival) (v : ℕ) : onSet (S.panel v) = Adaptive.onPanel S v := by
  funext b
  simp only [onSet,Adaptive.onPanel]

/-- The sites in the ball of radius ρ. -/
def ball (S : Arrival) (v : ℕ) (ρ : ℝ) : Finset ↥S.box :=
  Finset.univ.filter fun y => ‖place v S.o y.val‖ ≤ ρ

theorem mem_ball {S : Arrival} {v : ℕ} {y : ↥S.box} : y ∈ ball S v ρ ↔ ‖place v S.o y.val‖ ≤ ρ := by
  simp [ball]

theorem ball_panel (hρ : ρ < 16) (S : Arrival) (v : ℕ) : ball S v ρ ⊆ S.panel v :=
  fun _ hy => place_panel hρ (mem_ball.mp hy)

/-- The clock of a ball is at most the clock of a cutoff in the units of the record scale. -/
theorem ballClock_le (hν : IsFreeBoundaryState betaChi ν) {S : Arrival} {v : ℕ} (hq : 0 ≤ S.q)
    {ρ' : ℝ} (hρ : ρ < ρ') (s : ↥S.box → ℝ) : ballClock S.q (ball S v ρ) s ≤
      ENNReal.ofReal (((2:ℝ)^v)^3 * amplitude ν (2^v)) * lag ((medium hν v S hq).mark (cut ρ ρ')) S.q s := by
  have hb := amplitude_pos hν (2^v)
  have hN : 0 < ((2:ℝ)^v)^3 * amplitude ν (2^v) := by positivity
  rw [ballClock,lag,Finset.mul_sum]
  refine (Finset.sum_le_sum fun x hx => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => zero_le)
  rw [← mul_assoc,Medium.mark,cut_one hρ (mem_ball.mp hx),← ENNReal.ofReal_mul hN.le]
  change _ ≤ ENNReal.ofReal (((2:ℝ)^v)^3 * amplitude ν (2^v) *
    (1/(((2:ℝ)^v)^3 * amplitude ν (2^v)))) * _
  rw [mul_one_div_cancel hN.ne',ENNReal.ofReal_one,one_mul]

section
variable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) {l : List (Space → ℝ)} (hl : Windows l ρ)
include hp hp' hM hρ hA hl

theorem tide_leg : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
    Pristine ν S.q (S.panel v) → Record ν p A v → ∀ σ : ↥S.box → ℝ≥0∞,
      load S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
        (Adaptive.onPanel S v) S.q ≤ ENNReal.ofReal K * inflow S v σ := by
  obtain ⟨K,hK,hk⟩ := clock_flow (p := p) hν hp hp' hM hρ hA hl
  refine ⟨K,hK,fun S v h hpr hr σ => ?_⟩
  refine le_trans ?_ (hk S v h hpr hr σ)
  rw [final_total S.graph h.intact.nonneg]
  exact List.single_le_sum (fun _ _ => zero_le) _
    (List.mem_map_of_mem (List.mem_permutations.mpr (List.Perm.refl _)))

theorem tide_lag {φ : Space → ℝ} (hφ : Window φ ρ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ)
    (h : S.Ready M v), Pristine ν S.q (S.panel v) → Record ν p A v → ∀ σ : ↥S.box → ℝ≥0∞,
      final S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
        (Adaptive.onPanel S v) (fun s => lag ((medium hν v S h.intact.nonneg).mark φ) S.q s *
          lag ((medium hν v S h.intact.nonneg).mark φ) S.q s) S.q ≤
        ENNReal.ofReal K * inflow S v σ := by
  obtain ⟨K,hK,hk⟩ := clock_flow (p := p) (l := l ++ [φ,φ]) hν hp hp' hM hρ hA
    (hl.append fun ψ hψ => by simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hψ; rwa [hψ])
  refine ⟨K,hK,fun S v h hpr hr σ => ?_⟩
  refine le_trans ?_ (hk S v h hpr hr σ)
  have hm := measurable_lag ((medium hν v S h.intact.nonneg).mark φ) S.q
  refine (final_order S.graph h.intact.nonneg _ (hm.mul hm)).trans (le_of_eq ?_)
  congr 1
  funext s
  rw [List.map_append,tally_append]
  simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rfl

/-- One clock of the ball. -/
theorem tide_ball : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Arrival) (v : ℕ) (h : S.Ready M v),
    Pristine ν S.q (S.panel v) → Record ν p A v → ∀ σ : ↥S.box → ℝ≥0∞,
      final S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
        (Adaptive.onPanel S v) (ballClock S.q (ball S v ρ)) S.q ≤
        ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v))) * inflow S v σ := by
  have h₁ : ρ < (ρ+16)/2 := by linarith
  obtain ⟨K,hK,hk⟩ := clock_flow (p := p) (l := l ++ [cut ρ ((ρ+16)/2)]) hν hp hp' hM
    (show (ρ+16)/2 < 16 by linarith) hA ((hl.mono h₁.le).append (Windows.single (cut_window h₁)))
  refine ⟨K,hK,fun S v h hpr hr σ => ?_⟩
  have hq := h.intact.nonneg
  have hb := amplitude_pos hν (2^v)
  have hm := measurable_lag ((medium hν v S hq).mark (cut ρ ((ρ+16)/2))) S.q
  have ht := measurable_tally (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) S.q
  refine (final_order S.graph hq _ (measurable_ballClock S.q _)).trans ?_
  refine (final_mono S.graph hq fun s _ _ => mul_le_mul' le_rfl (ballClock_le hν hq h₁ s)).trans ?_
  have he : (fun s => tally (l.map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) S.q s *
      (ENNReal.ofReal (((2:ℝ)^v)^3 * amplitude ν (2^v)) *
        lag ((medium hν v S hq).mark (cut ρ ((ρ+16)/2))) S.q s)) =
      fun s => ENNReal.ofReal (((2:ℝ)^v)^3 * amplitude ν (2^v)) *
        tally ((l ++ [cut ρ ((ρ+16)/2)]).map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) S.q s := by
    funext s
    rw [List.map_append,tally_append]
    simp only [tally,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    ring
  rw [he,final_scale S.graph (measurable_tally _ _),mul_comm K,
    ENNReal.ofReal_mul (show 0 ≤ ((2:ℝ)^v)^3 * amplitude ν (2^v) by positivity),mul_assoc]
  exact mul_le_mul' le_rfl (hk S v h hpr hr σ)
end

/-- The largest cell alone and the tuples which are not separated. -/
theorem tide_cell (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (hM : 16 ≤ M)
    (hρ : ρ < 16) (hA : 0 ≤ A) : ∃ β : ℝ, 0 < β ∧ ∀ l, Windows l ρ → ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Arrival) (v i u : ℕ) (h : S.Ready M v), Pristine ν S.q (S.panel v) → Record ν p A v →
        i + u = v → ∀ σ : ↥S.box → ℝ≥0∞,
          final S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
            (Adaptive.onPanel S v) (cellMax (base S.o v) i (5+u)) S.q ≤
              ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v))) * inflow S v σ ∧
          final S.graph σ (l.map (medium hν v S h.intact.nonneg).mark : List (↥S.box → ℝ≥0∞))
            (Adaptive.onPanel S v) (crossing S.q (ball S v ρ) (base S.o v) i (5+u) m) S.q ≤
              ENNReal.ofReal (K * (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) *
                inflow S v σ := by
  have h₁ : ρ < (ρ+16)/2 := by linarith
  have h₂ : (ρ+16)/2 < 16 := by linarith
  obtain ⟨β,hβ,hf⟩ := cell_flow (p := p) (A := A) hν hp hp' hM h₂ hA
  refine ⟨β,hβ,fun l hl m => ?_⟩
  obtain ⟨K₁,hK₁,hk₁⟩ := hf l (hl.mono h₁.le)
  let κ := cut ρ ((ρ+16)/2)
  have hκ : Window κ ((ρ+16)/2) := cut_window h₁
  obtain ⟨K₂,hK₂,hk₂⟩ := hf (l ++ List.replicate (m+1) κ) ((hl.mono h₁.le).append fun ψ hψ => by
    rwa [List.eq_of_mem_replicate hψ])
  let c : ℝ := (((m+1:ℕ):ℝ)+1)^2 + (((m+1:ℕ):ℝ)+1)
  have hc : 0 ≤ c := by positivity
  refine ⟨K₁ + c*27*K₂,by positivity,fun S v i u h hpr hr hiu σ => ?_⟩
  have hq := h.intact.nonneg
  have hb := amplitude_pos hν (2^v)
  set b := ((2:ℝ)^v)^3 * amplitude ν (2^v)
  have hb₀ : 0 < b := by positivity
  have hu : (0:ℝ) < 2^u := by positivity
  have hcm := measurable_cellMax (Λ := S.box) (base S.o v) i (5+u)
  constructor
  · refine (final_order S.graph hq _ hcm).trans ?_
    have := hk₁ S v i u h hpr hr hiu σ
    simp only [mul_comm (cellMax _ _ _ _)] at this
    refine this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hle : ((2:ℝ)^u)^(-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ one_le_two) (by linarith)
    calc K₁*b*((2:ℝ)^u)^(-β) ≤ K₁*b*1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (K₁ + c*27*K₂)*b := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc (by norm_num : (0:ℝ) ≤ 27)) hK₂) hb₀.le]
  · refine (final_order S.graph hq _ (measurable_crossing _ _ _ _ _ _)).trans ?_
    set L : List (↥S.box → ℝ≥0∞) := l.map (medium hν v S hq).mark
    have hpt (s : ↥S.box → ℝ) : tally L S.q s * crossing S.q (ball S v ρ) (base S.o v) i (5+u) m s ≤
        ENNReal.ofReal (c*27*b^(m+1)) * (cellMax (base S.o v) i (5+u) s *
          tally ((l ++ List.replicate (m+1) κ).map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) S.q s) := by
      have h₃ := pow_le_pow_left₀ zero_le (ballClock_le (v := v) hν hq h₁ s) (m+1)
      have h₄ : tally ((List.replicate (m+1) κ).map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) S.q s =
          lag ((medium hν v S hq).mark κ) S.q s ^ (m+1) := by
        simp only [tally,List.map_replicate,List.prod_replicate]
      have h₅ : (((((m+1:ℕ):ℝ≥0∞)+1)^2 + (((m+1:ℕ):ℝ≥0∞)+1))) = ENNReal.ofReal c := by
        simp only [c]
        rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
      rw [List.map_append,tally_append,h₄]
      unfold crossing
      rw [h₅]
      change tally L S.q s * (ENNReal.ofReal c * (27 * _) * (ballClock S.q (ball S v ρ) s)^(m+1)) ≤ _
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h₃)).trans (le_of_eq ?_)
      rw [mul_pow,← ENNReal.ofReal_pow hb₀.le,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc]
      norm_num
      ring
    refine (final_mono S.graph hq fun s _ _ => hpt s).trans ?_
    rw [final_scale S.graph (X := fun s => cellMax (base S.o v) i (5+u) s *
      tally ((l ++ List.replicate (m+1) κ).map (medium hν v S hq).mark : List (↥S.box → ℝ≥0∞)) S.q s)
        (hcm.mul (measurable_tally _ _))]
    refine (mul_le_mul' le_rfl (hk₂ S v i u h hpr hr hiu σ)).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hpos : 0 ≤ K₁ * b^(m+2) * ((2:ℝ)^u)^(-β) := by positivity
    calc c*27*b^(m+1) * (K₂*b*((2:ℝ)^u)^(-β)) = (c*27*K₂)*b^(m+2)*((2:ℝ)^u)^(-β) := by ring
      _ ≤ (K₁ + c*27*K₂)*b^(m+2)*((2:ℝ)^u)^(-β) := by linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
