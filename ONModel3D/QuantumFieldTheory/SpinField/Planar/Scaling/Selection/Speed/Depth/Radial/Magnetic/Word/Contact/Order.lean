module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Room

/-! The per-leg constants for consecutive orders may be larger
than the initial constant. Increase them only inside the
fixed-order estimate and retain the common physical matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Filter Finset WordJet PowerSeries Real
open Meet.Weight (start)
open Cut.Program (gain gain_one)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {A : ℕ → ℝ} {N : ℕ → ℕ}
    {L j k : ℕ} {H K M ε δ c C : ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : ℕ → F.Tone → ℝ}

variable (h : Ordinary l F b A N p R ε C K c)
    (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hm : Margin ε b.inner b.outer)
    (hb : ∀ t : F.Tone, (b.scheme (form t)).Bounded L H)

variable {r : Realization b t} {f : Words t → Direction} {B : ℝ}

theorem Initial.mono (h : Initial b t ε j r f K δ)
    (hK : 1 ≤ K) (hB : K ≤ B) (hδ : 0 ≤ δ) : Initial b t ε j r f B δ := by
  have he (w : Words t) := pow_le_pow_left₀ (zero_le_one.trans hK) hB (w.card+1)
  exact ⟨fun w hw => (h.source w hw).trans (he w),fun w hw => (h.target w hw).trans (he w),
    fun w hw => (h.close w hw).trans (mul_le_mul_of_nonneg_left (he w) hδ)⟩

omit [Fintype κ] [DecidableEq κ] in
theorem Controlled.mono {M₀ : ℝ} (h : Controlled t ε j k f K M)
    (hK : 1 ≤ K) (hB : K ≤ B) (hM : 1 ≤ M) (hm : M ≤ M₀) :
    Controlled t ε j k f B M₀ :=
  fun w hw => (h w hw).trans (mul_le_mul hm
    (pow_le_pow_left₀ (zero_le_one.trans hK) hB _) (pow_nonneg (zero_le_one.trans hK) _)
    (zero_le_one.trans (hM.trans hm)))

omit [NormedSpace ℝ X] in
include h in
theorem Ordinary.two (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Ico (Meet.Weight.start C (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
      Controlled t ε j k (probe b p s j t x) K (M * exp (η*j)) ∧
      Controlled t ε j k (probe b p s (j+1) t x) K (M * exp (η*j)) := by
  obtain ⟨M,hM,hm⟩ := h.price k η he
  have he' := one_le_exp_iff.mpr he.le
  refine ⟨M * exp η,one_le_mul_of_one_le_of_one_le hM he',?_⟩
  filter_upwards [hm] with s hs t ht j hj x hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have h₁ := hs t ht j (mem_Icc.mpr ⟨hl,hu.le⟩) x hx
  have h₂ := hs t ht (j+1) (mem_Icc.mpr ⟨hl.trans (Nat.le_succ _),hu⟩) x hx
  exact ⟨h₁.mono h.size le_rfl (one_le_mul_of_one_le_of_one_le hM
    (one_le_exp_iff.mpr (by positivity))) (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (zero_le_one.trans hM) he') (exp_pos _).le),h₂.next⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
