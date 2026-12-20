module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ChordCovariance

/-! Weighted longitudinal covariance is bounded by a transverse
component pair. Both sides use the same finite torus law with the same
positive log-concave projection factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram Needle Multi
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]
    {g : T → Transverse i j → ℝ}

theorem chargeMean_covTest (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    {D E Y : (T → Spin N) → ℝ} (hD : Continuous D) (hE : Continuous E) (hY : Continuous Y)
    (C B : ℝ) :
    chargeMean β π i j g (covTest D E Y (chargeMean β π i j g D) C B) =
      chargeMean β π i j g (fun η => D η * E η) -
        chargeMean β π i j g D * chargeMean β π i j g E -
        C * chargeMean β π i j g Y := by
  have hz := hg.partition_pos β π
  unfold chargePartition at hz
  unfold chargeMean chargePartition
  rw [integral_covTest _ (hg.continuous_weight β π) hD hE hY,div_mul_cancel₀ _ hz.ne',
    sub_self,mul_zero,add_zero,sub_div,sub_div]
  ring

theorem chargeCov_upper [Nontrivial (Transverse i j)] (h : i ≠ j) (hβ : 0 ≤ β)
    (π : Site →+ T) (hg : IsChargeWeight i j g) (d e : Transverse i j) (u v : T) :
    chargeMean β π i j g (fun η => probe d u η * probe e v η) -
      chargeMean β π i j g (probe d u) * chargeMean β π i j g (probe e v) ≤
        ‖d‖ * ‖e‖ * chargeMean β π i j g (yy i u v) := by
  by_contra! hbad
  let m := chargeMean β π i j g (probe d u)
  let C := ‖d‖ * ‖e‖
  let A := covTest (probe d u) (probe e v) (yy i u v) m C
  have hc (B : ℝ) : Continuous (A B) :=
    continuous_covTest (continuous_probe d u) (continuous_probe e v) (continuous_yy i u v) m C B
  have ha (B : ℝ) : 0 < chargeMean β π i j g (A B) := by
    unfold A m
    rw [chargeMean_covTest β π hg (continuous_probe d u) (continuous_probe e v)
      (continuous_yy i u v)]
    exact sub_pos.mpr hbad
  obtain ⟨c,w,hp,hn⟩ := localize_weighted h hβ π hg (hc ‖e‖) (hc (-‖e‖)) (ha _) (ha _)
  let G := chordGraph hβ π c
  have ht := continuous_alongSpin h c
  exact no_covTest (productLaw w) (m := m) (C := C) (B := ‖e‖)
    (D := fun ω => probe d u (alongSpin h c ω))
    (E := fun ω => probe e v (alongSpin h c ω))
    (Y := fun ω => yy i u v (alongSpin h c ω))
    G.continuous_weight (fun _ => (Real.exp_pos _).le)
    ((continuous_probe d u).comp ht) ((continuous_probe e v).comp ht)
    ((continuous_yy i u v).comp ht) (fun _ => abs_probe_le e v _)
    (G.partition_pos w) (covariance_along h c G w d e u v) hp hn

theorem chargeCov_bound (h : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (g : T → Transverse i j → ℝ) (hg : IsChargeWeight i j g)
    (d e : Transverse i j) (u v : T) :
    let D := fun η : T → Spin N => ⟪d,(spinProj i j (η u)).val⟫_ℝ
    let E := fun η : T → Spin N => ⟪e,(spinProj i j (η v)).val⟫_ℝ
    |chargeMean β π i j g (fun η => D η * E η) -
      chargeMean β π i j g D * chargeMean β π i j g E| ≤
      ‖d‖ * ‖e‖ * chargeMean β π i j g (fun η => (η u).val i * (η v).val i) := by
  cases subsingleton_or_nontrivial (Transverse i j) with
  | inl _ =>
    have hd : d = 0 := Subsingleton.elim _ _
    simp [hd,chargeMean]
  | inr _ =>
    apply abs_sub_le_iff.mpr
    refine ⟨chargeCov_upper h hβ π hg d e u v,?_⟩
    have hm := chargeCov_upper h hβ π hg d (-e) u v
    simp only [norm_neg,probe,chargeMean,inner_neg_left,mul_neg,neg_mul,integral_neg,neg_div,
      neg_sub_neg] at hm
    exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
