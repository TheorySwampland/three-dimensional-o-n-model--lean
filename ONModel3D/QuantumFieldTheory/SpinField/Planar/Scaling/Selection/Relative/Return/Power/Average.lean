module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iteration of the shell budget at a prescribed inverse power.
The volume threshold remains inside the precision threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy NonGaussian
open Equator.Window.Ramp
open Equator.Window.Ramp.Shell (Layout Motion Problem Trial iterate choose_count)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube measurable_cube)
open Stress.Fixed.Construction.Displacement.Report
open scoped ENNReal

/-- The moving-shell information bound at order p, with the
number of shells chosen before their geometric thickness. -/
def Average (ν : Channel.State) (p : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ (y : Site) (σ : Channel.Field) (q : ℕ), (q = 1 ∨ q = 2) →
      ∀ L : ℝ, m ≤ L → L ≤ m ^ 3 →
      ∀ (P Q J S : Finset Site), P ⊆ move y (box (q * B)) →
        Disjoint Q (move y (box ⌊(8:ℝ) / 5 * (q * B : ℕ)⌋₊)) →
        Q ⊆ move y (box (7 * B)) → J ⊆ move y (box (7 * B)) →
        (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J = K.biUnion Layer.rect) →
        S ⊆ move y (box (7 * B)) →
      ∀ (a b : Fin n → ℝ) (d : Site → Fin n → ℝ) (Y : (Fin n → ℝ) → Panel),
        Layout δ a b → Motion M L y (q * B) a b S d Y →
        let μ := volumeLaw betaChi (move y (box (20 * B))) 0 σ
        (∫⁻ u in cube (Fin n), ENNReal.ofReal
          (cmi (White.H μ (boxSum ν B)) (truth P) (truth J ∪ (Y u).read) (truth Q))) ≤
          ENNReal.ofReal (C / m ^ p)

theorem average_one {ν : Channel.State} (h : Equator.Window.Ramp.Shell.Average ν) :
    Average ν 1 := by
  simpa only [Average, Equator.Window.Ramp.Shell.Average, pow_one] using h

variable {n p l B : ℕ} {M δ m X α C : ℝ} {ν : Channel.State}

private theorem terminal_power (hc : 0 < C) (hn : ((l + p : ℕ) : ℝ) ≤ α * n)
    (hm : 1 ≤ m) :
    (m ^ α)⁻¹ ^ n * (C * m ^ l) + 2 * (4 * C / m ^ p) ≤ 9 * C / m ^ p := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have he : m ^ (l + p) ≤ (m ^ α) ^ n := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm hn
  have hpow : 0 < m ^ (l + p) := by positivity
  have hrec := one_div_le_one_div_of_le hpow he
  rw [one_div, one_div] at hrec
  calc
    _ ≤ (m ^ (l + p))⁻¹ * (C * m ^ l) + 2 * (4 * C / m ^ p) := by
      rw [inv_pow]
      exact add_le_add (mul_le_mul_of_nonneg_right hrec (by positivity)) le_rfl
    _ = C / m ^ p + 2 * (4 * C / m ^ p) := by rw [pow_add]; field_simp
    _ = _ := by ring

/-- The one-shell hypotheses at the target error power. The start-up
cost and the contraction exponent can be chosen independently. -/
structure Bounds (g : Problem n M δ m B) (X : ℝ) (l p : ℕ) (α C : ℝ) : Prop where
  initial : ∀ u ∈ cube (Fin n), g.amount X 0 u ≤ ENNReal.ofReal (C * m ^ l)
  step : ∀ i : Fin n, ∀ u ∈ cube (Fin n), ∃ (Ω : Type) (_ : MeasurableSpace Ω),
    Nonempty (Trial g X i u (ENNReal.ofReal ((m ^ α)⁻¹ / 2)) (ENNReal.ofReal (C / m ^ p)) Ω)

theorem Bounds.final {g : Problem n M δ m B} (h : Bounds g X l p α C)
    (hB : 0 < B) (hδ : 0 < δ) (hc : 0 < C)
    (hn : ((l + p : ℕ) : ℝ) ≤ α * n) (hm : 1 ≤ m) (hα : 2 ≤ m ^ α) :
    (∫⁻ u in cube (Fin n), ENNReal.ofReal
      (cmi (White.H g.μ X) (truth g.P) (truth g.J ∪ (g.Y u).read) (truth g.Q))) ≤
        ENNReal.ofReal (9 * C / m ^ p) := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hh : (m ^ α)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hα
  have hs (i : Fin n) (u : Fin n → ℝ) (hu : u ∈ cube (Fin n)) :
      (∫⁻ t in Set.Icc (0:ℝ) 1, g.amount X (i.val + 1) (Function.update u i t)) ≤
        ENNReal.ofReal ((m ^ α)⁻¹) * g.amount X i.val u + ENNReal.ofReal (4 * C / m ^ p) := by
    obtain ⟨Ω, inst, ⟨T⟩⟩ := h.step i u hu
    have ha : ENNReal.ofReal ((m ^ α)⁻¹ / 2) + ENNReal.ofReal ((m ^ α)⁻¹ / 2) =
        ENNReal.ofReal ((m ^ α)⁻¹) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have he : ENNReal.ofReal (C / m ^ p) + ENNReal.ofReal (C / m ^ p) +
        ENNReal.ofReal (C / m ^ p) + ENNReal.ofReal (C / m ^ p) = ENNReal.ofReal (4 * C / m ^ p) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    exact (T.average hB hδ hu).trans_eq (by rw [ha, he])
  refine le_trans ?_ ((iterate (by positivity) hh (by positivity) (by positivity)
    (g.amount X) h.initial hs).trans (ENNReal.ofReal_le_ofReal (terminal_power hc hn hm)))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurable_cube (Fin n))] with u hu
  exact ENNReal.ofReal_le_ofReal (g.terminal X hB hu)

def Input (ν : Channel.State) (p : ℕ) : Prop :=
  ∃ (l : ℕ) (α : ℝ), 0 < α ∧ ∀ n : ℕ, 0 < n → ∀ M : ℝ, 1 ≤ M → ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℝ in atTop, ∀ᶠ B : ℕ in atTop,
      ∀ g : Problem n M δ m B, Bounds g (boxSum ν B) l p α C

theorem average_of_input (h : Input ν p) : Average ν p := by
  obtain ⟨l, α, hα, hs⟩ := h
  obtain ⟨n, hn, hl⟩ := choose_count (l + p) hα
  have hcount : ((l + p : ℕ) : ℝ) ≤ α * n :=
    (Nat.cast_le.mpr (Nat.le_succ (l + p))).trans hl
  refine ⟨n, hn, ?_⟩
  intro M hM δ hδ
  obtain ⟨C, hc, hd⟩ := hs n hn M hM δ hδ
  refine ⟨9 * C, by positivity, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 1,
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop 2)] with m hb hm ha
  filter_upwards [hb, eventually_ge_atTop 1] with B hg hB
  intro y σ q hq L h₁ h₂ P Q J S hp hr hQ hJ hk hS a b d Y hw ht
  let g : Problem n M δ m B :=
    ⟨y,σ,q,hq,L,h₁,h₂,P,Q,J,S,hp,hr,hQ,hJ,hk,hS,a,b,d,Y,hw,ht⟩
  exact (hg g).final hB hδ hc hcount hm ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
