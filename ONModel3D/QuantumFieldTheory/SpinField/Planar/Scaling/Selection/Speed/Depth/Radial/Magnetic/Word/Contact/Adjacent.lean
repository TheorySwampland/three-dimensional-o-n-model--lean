module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Coarse

/-! Fixed-order changes of the ordinary magnetic words propagate
through the actual formal inverse matrices. Use one larger
resolution threshold per order for the whole template family. -/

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

variable {D : ℝ} (hD : C ≤ D) (hr : Room F b ε D K c L H)

local notation "fee" => Cut.Wall.feeAt κ L H K
local notation "slots" => Short.slot (Book.unit b) (Book.base b) (Book.left b) (Book.right b) p

omit [NormedSpace ℝ X]
include h hb hD hr

set_option maxHeartbeats 1200000 in
theorem Ordinary.successive (k : ℕ) :
    ∃ E ≥ (1:ℝ), ∃ σ > (0:ℝ), ∃ B ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Ico (Meet.Weight.start E (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
      (code b t).Sized (slots s j t x) k B (gain k j σ) ∧
      (code b t).Sized (slots s (j+1) t x) k B (gain k j σ) ∧
      ∀ i, ∀ z ∈ (code b t).factors i, testNorm k 1
        (slots s j t x z - slots s (j+1) t x z) ≤ exp (-(2*σ)*j) * B^Cut.length z := by
  obtain ⟨d,hd,σ,hσ,B,hB,hg⟩ := h.refine k
  let K₁ := max K B
  have hk : 1 ≤ K₁ := h.size.trans (le_max_left ..)
  obtain ⟨M,hM,h₁⟩ := h.two k (fraction_pos k (half_pos hσ))
  let f := Cut.Wall.feeAt κ L H K₁
  have hf : 1 ≤ f := Cut.Wall.fee_ge_one L H hk
  have hp := (close_room h.decay f).and (gain_room hf hM hσ k)
  obtain ⟨E,hE,he⟩ := enlarge (F := F) hp (hr.one.trans (le_max_left D d))
  let K₂ := max (ceiling K₁ f) ((Fintype.card κ:ℝ)^2 * Cut.Wall.cost L H K₁)
  have hk' : K₁ ≤ K₂ := (ceiling_bounds K₁ f).1.trans (le_max_left ..)
  have h₄ : 4 ≤ K₂ := (ceiling_bounds K₁ f).2.1.trans (le_max_left ..)
  have hk₂ := hk.trans hk'
  refine ⟨E,(hr.one.trans (le_max_left ..)).trans hE,σ,hσ,K₂,hk₂,?_⟩
  filter_upwards [hg,h₁,h.physical] with s hs ht hi t hsize j hj x hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  obtain ⟨hc,hp',h₂,h₃⟩ := he t j hl
  obtain ⟨r,_,ha⟩ := hi t hsize
  have h₅ := (Layer.later (F.size_nonneg t) ((le_max_left ..).trans hE)).trans hl
  have h₆ := (Layer.later (F.size_nonneg t) ((le_max_right ..).trans hE)).trans hl
  have h₇ := (Layer.later (F.size_nonneg t) hD).trans h₅
  have h₈ := hr.valid t j h₅
  have h₉ := hs t hsize j (mem_Ico.mpr ⟨h₆,hu⟩) x hx
  have h₁₀ := ha j (mem_Icc.mpr ⟨h₇,hu.le⟩) x hx
  have h₁₁ := (ha (j+1) (mem_Icc.mpr ⟨h₇.trans (Nat.le_succ j),hu⟩) x hx).next h.size h.decay
  have h₁₂ := h₁₀.mono h.size (le_max_left K B) (exp_pos _).le
  have h₁₃ := h₁₁.mono h.size (le_max_left K B) (exp_pos _).le
  obtain ⟨hg₁,hg₂⟩ := ht t hsize j (mem_Ico.mpr ⟨h₇,hu⟩) x hx
  have hg₃ := hg₁.mono h.size (le_max_left K B) hp' le_rfl
  have hg₄ := hg₂.mono h.size (le_max_left K B) hp' le_rfl
  have hgain := gain_one hσ.le k j
  have hnorm := h₃.trans (le_mul_of_one_le_right (zero_le_one.trans hgain) hk₂)
  rw [fill_eq,fill_eq]
  refine ⟨h₁₂.sized (hb t) hk (exp_pos _).le hc h₈ hk' h₄ hp' h₂ hnorm hg₃,
    h₁₃.sized (hb t) hk (exp_pos _).le hc h₈ hk' h₄ hp' h₂ hnorm hg₄,?_⟩
  refine h₁₂.successive (hb t) hk (exp_pos _).le hc h₈ hk' hp' (exp_pos (-(4*σ)*j)).le
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (Nat.cast_nonneg j)))
    (small_change hσ (sq_nonneg _) (Cut.Wall.cost_nonneg L H hk)
      (le_max_right _ _) (mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans hp') (zero_le_one.trans hf)) _) (by norm_num)) h₃)
    h₁₃ hg₃ hg₄ ?_
  intro w hw
  exact (h₉ w hw).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_right K B) _) (exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
