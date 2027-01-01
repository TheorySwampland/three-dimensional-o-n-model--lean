module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Room

/-! Subexponential bounds on the ordinary coefficients and
the real endpoint error pass to a uniform slot estimate with
the same threshold at every order. -/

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

theorem Ordinary.coarse (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ M ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), ∀ x, ‖x‖ ≤ 1 →
      (code b t).Sized (slots s j t x) k (ceiling K fee) (M * gain k j η) := by
  obtain ⟨M,hM,hg⟩ := h.price k (fraction k η) (fraction_pos k he)
  obtain ⟨hk,h₄,_⟩ := ceiling_bounds K fee
  have ha : 1 ≤ fee := Cut.Wall.fee_ge_one L H h.size
  have hn := zero_le_one.trans ha
  have hm := zero_le_one.trans hM
  let V := M + (M*fee)^k*8
  have hv : 1 ≤ V := hM.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨V,hv,?_⟩
  filter_upwards [h.physical,hg] with s hs h₀ t ht j hj x hx
  obtain ⟨r,_,hi⟩ := hs t ht
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have h₁ := mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hD).trans hl,hu⟩
  obtain ⟨h₂,h₃,h₅⟩ := absorbed ha hM he.le k j
  have hh := one_le_mul_of_one_le_of_one_le hv (gain_one he.le k j)
  rw [fill_eq]
  exact (hi j h₁ x hx).sized (hb t) h.size (exp_pos _).le (hr.small t j hl)
    (hr.valid t j hl) hk h₄ h₂ h₃
    (h₅.trans (le_mul_of_one_le_right (zero_le_one.trans hh) (by linarith only [h₄])))
    (h₀ t ht j h₁ x hx)

theorem Ordinary.actual (hn : ∀ᶠ s in l, Meet.Weight.start D (A s) ≤ N s) :
    ∀ᶠ s in l, ∀ t, F.size t ≤ A s →
      ∃ u, R s t = (code b t).finish (RingHom.id ℝ) u ∧
        ∀ i, ∀ z ∈ (code b t).factors i,
        |coeff 0 (slots s (N s) t 0 z)| ≤ (ceiling K fee)^Cut.length z ∧
        |u z| ≤ (ceiling K fee)^Cut.length z ∧
        |coeff 0 (slots s (N s) t 0 z) - u z| ≤ exp (-c*N s) * (ceiling K fee)^Cut.length z := by
  filter_upwards [h.physical,hn] with s hs hn' t ht
  obtain ⟨r,he,hi⟩ := hs t ht
  have hl := (Meet.Weight.start_mono hr.one ht).trans hn'
  have h₁ := mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t) hD).trans hl,le_rfl⟩
  obtain ⟨hk,h₄,hf⟩ := ceiling_bounds K fee
  refine ⟨assign r.point r.gate,he.symm,?_⟩
  rw [fill_eq]
  exact (hi (N s) h₁ 0 (by simp)).recovery (hb t) h.size (exp_pos _).le
    (hr.small t _ hl) (hr.valid t _ hl) hk h₄ hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
