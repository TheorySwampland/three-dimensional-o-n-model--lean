module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Attach
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen

/-! The pressure of the torus with pendants and that of its lattice spins, moderate.md,
section 6, items 1 and 5. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open MeasureTheory LeeYang PhaseDiagram
open Anisotropy (weigh attach integral_attach continuous_value continuous_planar continuous_weigh
  weigh_pos pendantAction_eq)
open Large.Response (tilt continuous_tilt continuous_action mean_total level_mono)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)
open LayerBridge.Capacity (log_partition_sub_le mean_const_mul)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ} {p : Site →+ T} {a b : Fin N}

theorem partition_attach {ψ : Spin N → ℝ} (hψ : Continuous ψ) :
    partition (attach (Large.action β p) fun _ : T => ψ) =
      ∫ η, Real.exp (Large.action β p η) * ∏ x, weigh ψ (η x) ∂prior T N := by
  have h := integral_attach (T := T) (A := Large.action β p) (ψ := fun _ => ψ) (G := fun _ => 1)
    (Large.Response.continuous_action β p) (fun _ => hψ) continuous_const
  simp only [one_mul] at h
  exact h

theorem integrable_weight {ψ : Spin N → ℝ} (hψ : Continuous ψ) :
    Integrable (fun η : T → Spin N => Real.exp (Large.action β p η) * ∏ x, weigh ψ (η x))
      (prior T N) :=
  ((Large.Response.continuous_action β p).rexp.mul (continuous_finsetProd _ fun x _ =>
    (continuous_weigh hψ).comp (continuous_apply x))).integrable_of_hasCompactSupport
      (.of_compactSpace _)

omit [AddCommGroup T] in
theorem integrable_exp {H : (T → Spin N) → ℝ} (hH : Continuous H) :
    Integrable (fun η => Real.exp (H η)) (prior T N) :=
  hH.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Without terms on the pendants the lattice spins have their isotropic periodic law. -/
theorem partition_zero (β : ℝ) (p : Site →+ T) (a b : Fin N) :
    partition (pendantAction β p a b 0 0) =
      base N ^ Fintype.card T * partition (Large.action (N := N) β p) := by
  have h1 (u : Spin N) : weigh (fun t => 0 * t.val a + 0 * planar a b t) u = base N := by
    rw [← integral_base u]
    simp [weigh]
  have hψ : Continuous fun t : Spin N => 0 * t.val a + 0 * planar a b t :=
    ((continuous_value a).const_mul 0).add ((continuous_planar a b).const_mul 0)
  rw [pendantAction_eq, partition_attach hψ, partition, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [h1, Finset.prod_const, Finset.card_univ]
  ring

/-- The pressure of a small field on the pendants. -/
theorem partition_field_le (β : ℝ) (p : Site →+ T) (a b : Fin N) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) : partition (pendantAction β p a b 0 h) ≤
      base N ^ Fintype.card T * Real.exp (Fintype.card T * h ^ 2) *
        partition (tilt β p a (h * pullRatio N)) := by
  have hψ : Continuous fun t : Spin N => h * t.val a := (continuous_value a).const_mul h
  have he : pendantAction β p a b 0 h = attach (Large.action β p) fun _ t => h * t.val a := by
    rw [pendantAction_eq]
    simp only [zero_mul, add_zero]
  rw [he, partition_attach hψ, partition, ← integral_const_mul]
  refine integral_mono (integrable_weight hψ)
    ((integrable_exp (continuous_tilt β p a _)).const_mul _) fun η => ?_
  have h2 : ∏ x, weigh (fun t => h * t.val a) (η x) ≤
      ∏ x : T, base N * Real.exp (h * pullRatio N * (η x).val a + h ^ 2) :=
    Finset.prod_le_prod₀ (fun x _ => (weigh_pos hψ _).le) fun x _ => weigh_field_le a h0 h1 _
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, tilt,
    total]
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add]
  ring

theorem log_field_le (β : ℝ) (p : Site →+ T) (a b : Fin N) {h L : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ 1) (hL : 0 ≤ L) (hl : Large.Response.level β p a h ≤ L) :
    Real.log (partition (pendantAction β p a b 0 h)) -
      Real.log (partition (pendantAction β p a b 0 0)) ≤ Fintype.card T * (h ^ 2 + h * L) := by
  have hb := pow_pos (base_pos N) (Fintype.card T)
  have hA := continuous_action (N := N) β p
  have hκ := pullRatio_nonneg N
  have hr : h * pullRatio N ≤ h := mul_le_of_le_one_right h0 (pullRatio_le_one N)
  have hH : Continuous (pendantAction β p a b 0 h) :=
    Anisotropy.continuous_pendantAction β p a b 0 h
  have h2 := Real.log_le_log (LeeYang.partition_pos hH) (partition_field_le β p a b h0 h1)
  have ht := LeeYang.partition_pos (continuous_tilt β p a (h * pullRatio N))
  have hz := LeeYang.partition_pos hA
  rw [Real.log_mul (by positivity) ht.ne', Real.log_mul hb.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h2
  rw [partition_zero, Real.log_mul hb.ne' hz.ne']
  have h3 : Real.log (partition (tilt β p a (h * pullRatio N))) -
      Real.log (partition (Large.action (N := N) β p)) ≤ Fintype.card T * (h * L) := by
    refine (log_partition_sub_le hA (continuous_tilt β p a _)).trans ?_
    have h4 : (fun σ : T → Spin N => tilt β p a (h * pullRatio N) σ - Large.action β p σ) =
        fun σ => h * pullRatio N * total a σ := by
      funext σ
      simp only [tilt]
      ring
    rw [h4, mean_const_mul, mean_total]
    have h5 : Large.Response.level β p a (h * pullRatio N) ≤ L := (level_mono p β a hr).trans hl
    calc
      _ ≤ h * pullRatio N * (Fintype.card T * L) := by gcongr
      _ ≤ h * (Fintype.card T * L) := by gcongr
      _ = _ := by ring
  linarith

/-- The easy plane on the pendants is at least an easy plane on the lattice spins. -/
theorem log_plane_le (β : ℝ) (p : Site →+ T) (a b : Fin N) (s : ℝ) :
    Real.log (mean (Large.action β p) fun σ : T → Spin N =>
      Real.exp (s * planeRatio N * ∑ x, (planar a b (σ x) - 2 / N))) ≤
        Real.log (partition (pendantAction β p a b s 0)) -
          Real.log (partition (pendantAction β p a b 0 0)) - Fintype.card T * (s * (2 / N)) := by
  have hb := pow_pos (base_pos N) (Fintype.card T)
  have hA := continuous_action (N := N) β p
  have hz := LeeYang.partition_pos hA
  have hψ : Continuous fun t : Spin N => s * planar a b t := (continuous_planar a b).const_mul s
  have hG : Continuous fun σ : T → Spin N =>
      s * planeRatio N * ∑ x, (planar a b (σ x) - 2 / N) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ =>
      ((continuous_planar a b).comp (continuous_apply x)).sub continuous_const)
  have he : pendantAction β p a b s 0 =
      attach (Large.action β p) fun _ t => s * planar a b t := by
    rw [pendantAction_eq]
    simp only [zero_mul, zero_add]
  let I := ∫ η : T → Spin N, Real.exp (s * planeRatio N * ∑ x, (planar a b (η x) - 2 / N)) *
    Real.exp (Large.action β p η) ∂prior T N
  have hi : Integrable (fun η : T → Spin N => Real.exp (s * planeRatio N *
      ∑ x, (planar a b (η x) - 2 / N)) * Real.exp (Large.action β p η)) (prior T N) :=
    (hG.rexp.mul hA.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hI : 0 < I := by
    have h := LeeYang.partition_pos (H := fun σ => s * planeRatio N *
      ∑ x, (planar a b (σ x) - 2 / N) + Large.action β p σ) (hG.add hA)
    simp only [partition, Real.exp_add] at h
    exact h
  have h1 : base N ^ Fintype.card T * Real.exp (Fintype.card T * (s * (2 / N))) * I ≤
      partition (pendantAction β p a b s 0) := by
    rw [he, partition_attach hψ, ← integral_const_mul]
    refine integral_mono (hi.const_mul _) (integrable_weight hψ) fun η => ?_
    have h2 : ∏ x : T, base N * Real.exp (s * (2 / N.val) + s * planeRatio N *
        (planar a b (η x) - 2 / N.val)) ≤ ∏ x, weigh (fun t => s * planar a b t) (η x) :=
      Finset.prod_le_prod₀ (fun x _ => (mul_pos (base_pos N) (Real.exp_pos _)).le)
        fun x _ => weigh_plane_ge a b s _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add]
    ring
  have h3 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) hI.ne', Real.log_mul hb.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h3
  have h4 : mean (Large.action β p) (fun σ : T → Spin N =>
      Real.exp (s * planeRatio N * ∑ x, (planar a b (σ x) - 2 / N))) =
        I / partition (Large.action (N := N) β p) := rfl
  rw [h4, Real.log_div hI.ne' hz.ne', partition_zero, Real.log_mul hb.ne' hz.ne']
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
