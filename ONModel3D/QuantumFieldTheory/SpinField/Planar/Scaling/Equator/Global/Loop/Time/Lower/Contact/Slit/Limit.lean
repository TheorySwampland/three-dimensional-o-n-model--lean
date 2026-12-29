module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.LimitScalar
public import UniqueCFT.Entropy.Contact.Seam
public import UniqueCFT.Entropy.Pulse.Increment
import UniqueCFT.Conformal.WordVacuum
import UniqueCFT.Entropy.Isolated.Exterior
import UniqueCFT.Entropy.WordAncilla
import Mathlib.Tactic.Linarith

/-! Mutual information against a decreasing family with scalar intersection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Filter Set Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {Y F B C : VonNeumannAlgebra H} {Z : ℕ → VonNeumannAlgebra H}

private theorem factor_limit (hΩ : ‖Ω‖ = 1) (hF : Factor F) (hApart : Apart F (Z 0))
    (hZ : Antitone Z)
    (hs : ∀ T : H →L[ℂ] H, (∀ n, T ∈ Z n) → ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)) :
    Tendsto (fun n => mutualInfo Ω F (Z n)) atTop (𝓝 0) := by
  let X := Amplification.full H
  have hsubset (n : ℕ) : (Z n).commutant ≤ X := fun _ _ => trivial
  have hscalar {K : VonNeumannAlgebra H} (hK : ∀ n, (Z n).commutant ≤ K)
      (b : H →L[ℂ] H) (hb : b ∈ K.commutant) : ∃ c : ℂ, b = c • (1 : H →L[ℂ] H) := by
    apply hs b
    intro n
    have hn : b ∈ (Z n).commutant.commutant := anti (hK n) hb
    rwa [VonNeumannAlgebra.commutant_commutant] at hn
  have hgenerate (K : VonNeumannAlgebra H) (hK : ∀ n, (Z n).commutant ≤ K) : X ≤ K := by
    intro T _
    rw [← K.commutant_commutant]
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro b hb
    obtain ⟨c,rfl⟩ := hscalar hK b hb
    rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have ht := Isolated.exterior_tendsto hΩ hF
    (show Monotone (fun n => (Z n).commutant) from fun _ _ hn => anti (hZ hn))
    hsubset hgenerate hApart
  simpa only [VonNeumannAlgebra.commutant_commutant,mutual_scalar hΩ (hscalar hsubset)] using ht

private theorem remainder (hΩ : ‖Ω‖ = 1) (hr : Recovery Ω) (ha : Apart Y C)
    (hF : F ≤ Y) (hB : B ≤ C) (hBapp : Approximable B) (hCapp : Approximable C)
    (hi : FiniteInfo Ω Y C) :
    mutualInfo Ω Y B - mutualInfo Ω F B ≤ mutualInfo Ω Y C - mutualInfo Ω F C := by
  have hab : Apart Y B := ha.mono le_rfl hB
  have hiC := hi.swap hΩ ha
  have hiB := (hi.mono hΩ le_rfl hB).swap hΩ hab
  have he := chargeAt_mono Ω F Y hB
  rw [hiB.charge_inclusion hΩ hr hBapp hF hab,hiC.charge_inclusion hΩ hr hCapp hF ha] at he
  have hh := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hiC.mutual_mono hΩ hF))).mp he
  rwa [mutual_swap hΩ hab.symm,mutual_swap hΩ (hab.mono hF le_rfl).symm,
    mutual_swap hΩ ha.symm,mutual_swap hΩ (ha.mono hF le_rfl).symm] at hh

theorem mutual_tendsto_zero_of_approx (hΩ : ‖Ω‖ = 1) (hr : Recovery Ω)
    (hY : Approximable Y) (happ : ∀ n, Approximable (Z n))
    (hZ : Antitone Z) (hi : FiniteInfo Ω Y (Z 0)) (ha : Apart Y (Z 0))
    (hs : ∀ T : H →L[ℂ] H, (∀ n, T ∈ Z n) → ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)) :
    Tendsto (fun n => mutualInfo Ω Y (Z n)) atTop (𝓝 0) := by
  obtain ⟨F,hF⟩ := hY
  have htest := hi.tendsto_inner_left hΩ ha (hF.inner Ω)
  have hsmall : Tendsto (fun m => mutualInfo Ω Y (Z 0) - mutualInfo Ω (F m) (Z 0))
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := mutualInfo Ω Y (Z 0))).sub htest
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := (hsmall.eventually_lt_const (half_pos hε)).exists
  have ht := factor_limit hΩ (hF.factor m) (ha.mono (hF.subset m) le_rfl) hZ hs
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mutual_nonneg hΩ _ _)]
  have hl := remainder hΩ hr ha (hF.subset m) (hZ (Nat.zero_le n)) (happ n) (happ 0) hi
  linarith only [hn,hm,hl]

theorem mutual_tendsto_zero [TopologicalSpace.SeparableSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Y : Set ℂ} {A : ℕ → Set ℂ}
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hY : IsOpen Y) (hwY : Window Y) (hAo : ∀ n, IsOpen (A n)) (hAw : ∀ n, Window (A n))
    (hA : Antitone A) (hi : FiniteInfo Ω (M Y) (M (A 0))) (hd : Disjoint Y (A 0))
    (hs : ∀ T : H →L[ℂ] H, (∀ n, T ∈ M (A n)) → ∃ c : ℂ, T = c • (1 : H →L[ℂ] H)) :
    Tendsto (fun n => mutualInfo Ω (M Y) (M (A n))) atTop (𝓝 0) :=
  mutual_tendsto_zero_of_approx hΩ (vacuum hΩ).recovery (hm.matrix _ hY hwY.bounded)
    (fun n => hm.matrix _ (hAo n) (hAw n).bounded) (hm.isotone.comp_antitone hA) hi (hm.locality hd) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
