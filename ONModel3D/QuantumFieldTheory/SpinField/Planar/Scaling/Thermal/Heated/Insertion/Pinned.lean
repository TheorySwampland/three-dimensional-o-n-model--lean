module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Kernel

/-! Thermal labels at fixed positions next to the summed ones. The vacuum
correction runs over both kinds. After the summation it leaves one series
for each set of fixed labels absorbed by the vacuum, and these series do
not depend on the other factors of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open MeasureTheory PowerSeries Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
open Dose Dose.Forest Dose.Cumulant

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K n q : ℕ}

/-- The vacuum factor of the summed labels together with a set of fixed ones. -/
def absorbed (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (z : Fin q → LatticeBond) (s : Finset (Fin q)) : Vacuum :=
  fun n x => expo (-truncate K (block ν T M R (Sum.elim x z)))
    ((univ : Finset (Fin n)).disjSum s)

theorem absorbed_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (z : Fin q → LatticeBond) : absorbed ν T M R K z ∅ = vacuum ν T M R K := by
  funext n x
  have h : (univ : Finset (Fin n)).disjSum (∅ : Finset (Fin q)) =
      univ.map Function.Embedding.inl := disjSum_empty _
  rw [absorbed,h,vacuum_map]
  rfl

private theorem absorbed_select (z : Fin q → LatticeBond) (s : Finset (Fin q))
    (x : Fin n → LatticeBond) (A : Finset (Fin n)) :
    absorbed ν T M R K z s A.card (select A x) =
      expo (-truncate K (block ν T M R (Sum.elim x z))) (A.disjSum s) := by
  let φ : Fin A.card ↪ Fin n := A.equivFin.symm.toEmbedding.trans (.subtype (· ∈ A))
  let ψ : Fin A.card ⊕ Fin q ↪ Fin n ⊕ Fin q := φ.sumMap (.refl _)
  have hA (i : Fin n) : i ∈ A ↔ ∃ a, φ a = i :=
    ⟨fun h => ⟨A.equivFin ⟨i,h⟩,by simp [φ]⟩,by rintro ⟨a,rfl⟩; exact (A.equivFin.symm a).2⟩
  have hψ : ((univ : Finset (Fin A.card)).disjSum s).map ψ = A.disjSum s := by
    ext i
    rcases i with i | i <;> simp [ψ,Function.Embedding.sumMap,hA]
  have he : Sum.elim x z ∘ ψ = Sum.elim (select A x) z := by
    funext i
    rcases i with i | i <;> rfl
  rw [absorbed,← he,← vacuum_map,hψ]

/-- Expansion of the corrected word in the fixed labels. -/
theorem corrected_pinned (z : Fin q → LatticeBond) (x : Fin n → LatticeBond)
    (σ : SpinConfiguration 2) :
    corrected ν T M R K (Sum.elim x z) univ σ =
      ∑ s : Finset (Fin q), (∏ i ∈ sᶜ, thermal ν T M R (z i) σ) *
        word (absorbed ν T M R K z s) (fun e => thermal ν T M R e σ) n x := by
  rw [corrected,wick,mul_comm,Series.mul_apply]
  let f (A : Finset (Fin n)) (s : Finset (Fin q)) :=
    expo (-truncate K (block ν T M R (Sum.elim x z))) (A.disjSum s) *
      ((∏ i ∈ Aᶜ, thermal ν T M R (x i) σ) * ∏ i ∈ sᶜ, thermal ν T M R (z i) σ)
  have h : (∑ S ∈ (univ : Finset (Fin n ⊕ Fin q)).powerset,
      expo (-truncate K (block ν T M R (Sum.elim x z))) S *
        power (fun i => thermal ν T M R (Sum.elim x z i) σ) (univ \ S)) =
      ∑ p : Finset (Fin n) × Finset (Fin q), f p.1 p.2 := by
    refine sum_nbij' (fun S => (S.toLeft,S.toRight)) (fun p => p.1.disjSum p.2)
      (fun _ _ => mem_univ _) (fun _ _ => mem_powerset.mpr (subset_univ _))
      (fun S _ => toLeft_disjSum_toRight) (fun p _ => by simp) fun S _ => ?_
    dsimp only [f]
    rw [toLeft_disjSum_toRight,← compl_eq_univ_sdiff,power]
    refine congrArg (_ * ·) ?_
    have hc : Sᶜ = S.toLeftᶜ.disjSum S.toRightᶜ := by
      ext i
      rcases i with i | i <;> simp
    rw [hc,prod_disjSum]
    rfl
  rw [h,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun s _ => ?_
  rw [word,mul_sum]
  refine sum_congr ?_ fun A _ => ?_
  · simp
  rw [absorbed_select]
  ring

/-- The word with fixed thermal labels, integrated against an arbitrary
continuous reading. -/
def pinned (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (z : Fin q → LatticeBond) (F : SpinConfiguration 2 → ℝ) (x : Fin n → LatticeBond) : ℝ :=
  ∫ σ, corrected ν T M R K (Sum.elim x z) univ σ * F σ ∂ν.toMeasure

private theorem word_coefficient (hR : 0 < R) (v : Vacuum) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) (n : ℕ) :
    coeff n (series M R v * source ν (score ν T M R) F) =
      mass M R (fun x : Fin n → LatticeBond =>
        ∫ σ, word v (fun e => thermal ν T M R e σ) n x * F σ ∂ν.toMeasure) / n.factorial := by
  let H (x : Fin n → LatticeBond) (σ : SpinConfiguration 2) :=
    word v (fun e => thermal ν T M R e σ) n x * F σ
  have hw (x : Fin n → LatticeBond) :
      Continuous (fun σ => word v (fun e => thermal ν T M R e σ) n x) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun _ _ =>
      continuous_thermal ν T M R _)
  have hi (x) : Integrable (H x) ν.toMeasure :=
    ((hw x).mul hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : mass M R (fun x => ∫ σ, H x σ ∂ν.toMeasure) =
      ∫ σ, mass M R (fun x => H x σ) ∂ν.toMeasure := by
    simp only [mass]
    rw [integral_div,integral_finsetSum _ fun x _ => hi x]
  have hs (σ) : mass M R (fun x => H x σ) =
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * (mass M R (v j) *
        (score ν T M R σ ^ (n-j) * F σ)) := by
    simp only [H]
    rw [mass,← sum_mul,mul_div_right_comm]
    change mass M R (word v (fun e => thermal ν T M R e σ) n) * F σ = _
    rw [word_mass,sum_thermal hR]
    simp only [sum_mul,mul_assoc]
  have hj (j : ℕ) : Integrable (fun σ => (n.choose j : ℝ) *
      (mass M R (v j) * (score ν T M R σ ^ (n-j) * F σ))) ν.toMeasure :=
    (continuous_const.mul (continuous_const.mul
      (((continuous_score ν T M R).pow _).mul hF))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  change _ = mass M R (fun x => ∫ σ, H x σ ∂ν.toMeasure) / n.factorial
  rw [he]
  simp_rw [hs]
  rw [integral_finsetSum _ fun j _ => hj j]
  simp_rw [integral_const_mul]
  rw [source,series_mul]
  simp only [mul_assoc]

/-- The generating series of the words with fixed labels. -/
def pinnedSeries (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (z : Fin q → LatticeBond) (F : SpinConfiguration 2 → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => mass M R (pinned ν T M R K z F (n := n)) / n.factorial

theorem pinnedSeries_eq (hR : 0 < R) (z : Fin q → LatticeBond) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    pinnedSeries ν T M R K z F = ∑ s : Finset (Fin q), series M R (absorbed ν T M R K z s) *
      source ν (score ν T M R) (fun σ => (∏ i ∈ sᶜ, thermal ν T M R (z i) σ) * F σ) := by
  have hp (s : Finset (Fin q)) :
      Continuous (fun σ => (∏ i ∈ sᶜ, thermal ν T M R (z i) σ) * F σ) :=
    (continuous_finsetProd _ fun _ _ => continuous_thermal ν T M R _).mul hF
  ext n
  rw [pinnedSeries,coeff_mk,map_sum]
  simp_rw [word_coefficient hR _ (hp _)]
  rw [← sum_div,← mass_additive]
  refine congrArg (· / _) (congrArg (mass M R) (funext fun x => ?_))
  have hw (v : Vacuum) :
      Continuous (fun σ => word v (fun e => thermal ν T M R e σ) n x) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun _ _ =>
      continuous_thermal ν T M R _)
  have hi (s : Finset (Fin q)) : Integrable (fun σ =>
      word (absorbed ν T M R K z s) (fun e => thermal ν T M R e σ) n x *
        ((∏ i ∈ sᶜ, thermal ν T M R (z i) σ) * F σ)) ν.toMeasure :=
    ((hw _).mul (hp s)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [pinned,← integral_finsetSum _ fun s _ => hi s]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [corrected_pinned,sum_mul]
  exact sum_congr rfl fun s _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
