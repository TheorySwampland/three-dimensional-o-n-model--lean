module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Resampling
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.FieldLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.BulkPressure

/-! The nonuniform sign choice of os/vector/activate.md (7).
Optimize separately for each exterior, before integration. Only the
absolute errors and the patch mean need to be measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem sum_shifted (μ : ProbabilityMeasure (SpinConfiguration N)) (a : Site)
    (p : Fin k → Slot i j) :
    ∑ b : Fin k → Bool, readings μ (shifted a (window p b)) = 2^k := by
  unfold readings
  rw [← integral_finsetSum _ (fun b _ =>
    (shifted a (window p b)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have he (σ : SpinConfiguration N) :
      ∑ b : Fin k → Bool, shifted a (window p b) σ = 2^k :=
    sum_productTest p (pr i j (shift a σ))
  simp only [he,integral_const,probReal_univ,one_smul]

theorem sum_window (μ : ProbabilityMeasure (SpinConfiguration N)) (p : Fin k → Slot i j) :
    ∑ b : Fin k → Bool, readings μ (window p b) = 2^k := by
  have hz (F : C(SpinConfiguration N,ℝ)) : shifted 0 F = F := by
    ext σ
    change F (shift 0 σ) = F σ
    rw [show shift 0 σ = σ by funext x; simp [shift]]
  simpa only [hz] using sum_shifted μ 0 p

theorem abs_le_max_sign (f : (Fin k → Bool) → ℝ) (hf : ∑ b, f b = 0) :
    ∃ c, ∀ b, |f b| ≤ 2^k * f c := by
  obtain ⟨c,_,hc⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have hc' (b : Fin k → Bool) := hc b (Finset.mem_univ _)
  have hz : 0 ≤ f c := by
    by_contra! h
    exact (Finset.sum_neg (fun b _ => lt_of_le_of_lt (hc' b) h)
      Finset.univ_nonempty).ne hf
  refine ⟨c,fun b => ?_⟩
  have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun _ => f c)
    (fun _ _ => hz) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum (s := Finset.univ) (f := fun a => f c - f a)
    (fun a _ => sub_nonneg.mpr (hc' a)) (Finset.mem_univ b)
  rw [Finset.sum_sub_distrib,hf,sub_zero] at h2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h1 h2
  exact abs_le.mpr ⟨by linarith,(hc' b).trans h1⟩

def gap (β : ℝ) (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : Fin k → Slot i j) (σ : SpinConfiguration N) (a : Site) (b : Fin k → Bool) : ℝ :=
  resample β Λ (shifted a (window p b)) σ - readings ν (window p b)

theorem signs (β : ℝ) (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : Fin k → Slot i j) (σ : SpinConfiguration N) :
    ∃ c : Site → Fin k → Bool, ∀ a b,
      |gap β Λ ν p σ a b| ≤ 2^k * gap β Λ ν p σ a (c a) := by
  have hz (a : Site) : ∑ b, gap β Λ ν p σ a b = 0 := by
    have he := sum_shifted (updateLaw β Λ σ) a p
    simp only [readings,integral_updateLaw] at he
    rw [show gap β Λ ν p σ a = fun b =>
      resample β Λ (shifted a (window p b)) σ - readings ν (window p b) from rfl,
      Finset.sum_sub_distrib,he,sum_window,sub_self]
  choose c hc using fun a => abs_le_max_sign _ (hz a)
  exact ⟨c,hc⟩

def patch (e : Fin N) (Λ : Finset Site) : C(SpinConfiguration N,ℝ) :=
  ⟨_,continuous_patchTotal e Λ⟩

theorem integral_patch_zero (e : Fin N) (Λ : Finset Site)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    (∫ σ, resample β Λ (patch e Λ) σ ∂μ.toMeasure) = 0 := by
  have h := integral_update_of_gibbs hg Λ
    ((patch e Λ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [integral_updateLaw] at h
  rw [← h]
  have hz : magnetization μ = 0 :=
    norm_le_zero_iff.mp ((norm_magnetization_le ht hg).trans_eq hm)
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => (σ x).val e :=
    (EuclideanSpace.proj e).continuous.comp (continuous_spin N x)
  change (∫ σ, ∑ x ∈ Λ, (σ x).val e ∂μ.toMeasure) = 0
  rw [integral_finsetSum _ (fun x _ =>
    (hc x).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp [integral_spin_component ht,hz]

/-- Consequence of any estimate valid uniformly for the sign tables. -/
theorem mean_abs_le (e : Fin N) (Λ A : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N))
    (p : Fin k → Slot i j) (b : Fin k → Bool) {s h B : ℝ} (hs : 0 ≤ s)
    (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hb : ∀ σ : SpinConfiguration N, ∀ c : Site → Fin k → Bool,
      s * ∑ a ∈ A, gap β Λ ν p σ a (c a) + h * resample β Λ (patch e Λ) σ ≤ B) :
    s * ∑ a ∈ A, localError β Λ (window p b) (readings ν (window p b)) μ a ≤ 2^k * B := by
  let G := fun a σ => |gap β Λ ν p σ a b|
  let H := fun σ => h * resample β Λ (patch e Λ) σ
  have hc (a : Site) : Continuous (G a) :=
    ((continuous_resample _ _ _).sub continuous_const).abs
  have hh : Continuous H := (continuous_resample _ _ _).const_mul h
  let X := fun σ => s * ∑ a ∈ A, G a σ
  have hx : Continuous X := (continuous_finsetSum _ (fun a _ => hc a)).const_mul s
  have hu (σ : SpinConfiguration N) : X σ + 2^k * H σ ≤ 2^k * B := by
    obtain ⟨c,hc⟩ := signs β Λ ν p σ
    have ha := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := A)
      fun a _ => hc a b) hs
    rw [← Finset.mul_sum,mul_left_comm] at ha
    refine (add_le_add ha (le_refl (2^k * H σ))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb σ c) (by positivity)
  have hi := integral_mono (μ := μ.toMeasure)
    ((hx.add (hh.const_mul (2^k))).integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (2^k * B)) hu
  change (∫ σ, X σ + 2^k * H σ ∂μ.toMeasure) ≤ _ at hi
  rw [integral_const,probReal_univ,one_smul,integral_add
    (hx.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hh.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul]
    at hi
  dsimp only [X,H] at hi
  rw [integral_const_mul,integral_finsetSum _ (fun a _ =>
    (hc a).integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul,
    integral_patch_zero e Λ hm ht hg,mul_zero,mul_zero,add_zero] at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
