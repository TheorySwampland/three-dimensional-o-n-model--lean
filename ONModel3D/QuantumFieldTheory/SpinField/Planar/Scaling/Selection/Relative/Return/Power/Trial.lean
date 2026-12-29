module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Turn.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Magnetic.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Adapt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assemble the actual variable-height shell trial with the chosen
order for both magnetic clipping and relative replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy NonGaussian Critical
open Equator.Window.Ramp Equator.Window.Ramp.Shell
open Budget.Plan (Reserve Grid)
open Budget.Plan.Scale (precision precision_pos)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report
open scoped ENNReal

section

variable {ν : Channel.State} {J k : ℕ} {M α C κ : ℝ} {a : Reserve α J}

theorem eventually_replacement (hν : IsFreeBoundaryState betaChi ν) (hM : 1 ≤ M)
    (hr : ShellReplacement a ν C (max 1 (M * (4*slidingConstant))) κ k) :
    ∀ᶠ m : ℝ in atTop, ∀ {n B p q : ℕ} {δ : ℝ} {hδ : 0 < δ}
      {g : Problem n M δ m B} {i : Fin n} (w : Draw g hδ i ν a C p q 4), 0 < B →
      ∀ v ∈ cube (Fin n), Restoration.Replaced w.t k w.U g.μ (boxSum ν B) g.W g.P
        (truth g.J ∪ (g.retained i v w.W).read) (g.active v w.W) w.W κ := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop z,eventually_ge_atTop M,
    bills hν Current.bounded_twist] with m hm hm' he
  intro n B p q δ hδ g i w hb v hv
  have ht := Threshold.boxSum_pos hν g.R
  have hs := precision_pos hν w.t.α w.t.resolution.inner (hb.trans_le g.unit_le)
  have hL := zero_lt_two.trans_le w.selected.large
  have hM' := zero_lt_one.trans_le hM
  have hdis := (g.cost_order hδ i).1.mono_right (w.ring.trans (g.ring_outer hδ i))
  have hu := (w.upper_rate hν hb hM'.le).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (div_nonneg hs.le ht.le))
  exact hz _ (hm.trans w.selected_ratio) (Λ := g.Λ) (V := g.W) (J₀ := g.J) (P := g.P)
    w.t (g.coreGap hδ i) g.σ (boxSum ν B) (M*g.L) (g.retained i v w.W) (g.active v w.W)
    w.alignment w.width (w.small.trans (Nat.cast_le.mpr g.unit_le))
    (g.in_region hb) g.contains (union_subset (union_subset g.jin w.room) g.P_local)
    hdis (g.retained_disjoint i v w.ring) (g.retained_fits i hv w.W) (g.active_fits i hv w.ring)
    (Threshold.boxSum_pos hν B) (Threshold.boxSum_mono hν g.unit_le)
    (mul_nonneg hM'.le hL.le) hu (he hM hm' w hb v hv).2

end

variable {ν : Channel.State} {n B J p q s k : ℕ} {M δ m α C K κ F : ℝ}
    {a : Reserve α J} {i : Fin n} {u : Fin n → ℝ}
    {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw g hδ i ν a C p q s)

theorem substitute (hm : 1 ≤ m) (hk : 0 < κ) (hr : 2 ≤ m^κ)
    (u : Fin n → ℝ) (t : ℝ)
    (hs : let v := Function.update u i t
      Restoration.Replaced w.t k w.U g.μ (boxSum ν B) g.W g.P (truth g.J ∪ (g.retained i v w.W).read)
        (g.active v w.W) w.W (2*κ)) :
    (∫⁻ ω, gain g (boxSum ν B) i u t (w.t.A w.U ω) ∂(w.t.law w.U).toMeasure) ≤
      (w.trial u t + ENNReal.ofReal (1 / ratio g.R w.j ^ k)) +
        ENNReal.ofReal ((m^κ)⁻¹ / 2) * ENNReal.ofReal
          (g.budget (boxSum ν B) i (Function.update u i t) w.W) := by
  have hn := zero_lt_one.trans w.selected.one
  dsimp only [Restoration.Replaced] at hs
  rw [← g.split_read i (Function.update u i t) w.ring,← g.budget_eq] at hs
  refine hs.trans ?_
  rw [add_assoc,add_comm (ENNReal.ofReal (1 / ratio g.R w.j ^ k)) _]
  refine add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (w.replacement_scale hm hk hr)) _

def trialOfDraw (hm : 1 ≤ m) (hκ : 0 < κ) (hr : 2 ≤ m^κ) (hc : 2 ≤ F)
    (hu : u ∈ cube (Fin n))
    (hs : ∀ v ∈ cube (Fin n), Restoration.Replaced w.t k w.U g.μ (boxSum ν B) g.W g.P
      (truth g.J ∪ (g.retained i v w.W).read) (g.active v w.W) w.W (2*κ))
    (hmag : (∫⁻ t in Set.Icc (0:ℝ) 1, w.trial u t) ≤
      ENNReal.ofReal ((m^κ)⁻¹ / 2) * g.amount (boxSum ν B) i.val u + ENNReal.ofReal (1/m^k))
    (haux : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ L R : Panel,
      L.support ⊆ g.leftBand i ∧ R.support ⊆ g.rightBand i ∧
      ENNReal.ofReal (g.left (boxSum ν B) i (Function.update u i t) L) ≤ ENNReal.ofReal (F/m^k) ∧
      ENNReal.ofReal (g.right (boxSum ν B) i (Function.update u i t) R) ≤ ENNReal.ofReal (F/m^k) ∧
      (∫⁻ ω, bridge g (boxSum ν B) i u t L R (w.t.A w.U ω) ∂(w.t.law w.U).toMeasure) ≤
        ENNReal.ofReal (F/m^k)) :
    Trial g (boxSum ν B) i u (ENNReal.ofReal ((m^κ)⁻¹ / 2))
      (ENNReal.ofReal (F/m^k)) (w.t.Ω w.U) where
  ρ := w.t.law w.U
  A := w.t.A w.U
  measurable := w.avoids.measurable
  W := w.W
  center := w.center
  subset := w.t.chosen (g.coreGap hδ i) w.width
  magnetic := fun t => w.trial u t + ENNReal.ofReal (1 / ratio g.R w.j ^ k)
  substitute := fun t ht => substitute w hm hκ hr u t (hs _ (update_mem hu i ht))
  integrate := by
    have hm₀ := zero_lt_one.trans_le hm
    have hratio := one_div_le_one_div_of_le (pow_pos hm₀ k)
      (pow_le_pow_left₀ hm₀.le w.selected_ratio k)
    rw [lintegral_add_right _ measurable_const,setLIntegral_const,
      Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
    refine (add_le_add hmag (ENNReal.ofReal_le_ofReal hratio)).trans ?_
    rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by norm_num; exact hc) (pow_nonneg hm₀.le _)))
  auxiliary := haux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power
end
