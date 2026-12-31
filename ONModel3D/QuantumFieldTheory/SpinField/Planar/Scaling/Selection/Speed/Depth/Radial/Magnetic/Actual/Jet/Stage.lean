module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Run
import Mathlib.Tactic.Linarith

/-! Choose the dual indices before requesting any field moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}

def Stage (l : Filter ℕ) (R : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hh : ∀ s i, Homogeneous (q s i)) (D : Detector A X) (hN : D.sites ⊆ box N)
    (hs : ∀ s, N ≤ S s) (w : Solvers q S X) (r : ℝ) (n : ℕ)
    (V : Panel A X S) : Prop :=
  ∃ j t : ℕ, 2 ≤ j ∧ ∀ k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∃ e > (0:ℝ),
    ∀ γ₀ > (0:ℝ), ∃ γ ∈ Set.Ioo (0:ℝ) γ₀, ∃ B > (0:ℝ),
    ∃ C₁ > (0:ℝ), ∃ C₂ ≥ (0:ℝ), ∃ C₃ > (0:ℝ),
    ∀ᶠ s in l, ∃ ht, ∀ x, ‖x‖ ≤ 1 →
      Run β hc hκ (hq s) D hN (hs s) (hh s) (R s) ht (w s) k j t d γ r
        C₁ C₂ C₃ n (V s x) x ∧
      ∀ i < 2*R s, Decays (q s (i+1)) 2 e (B*discount γ (i-R s)) (V s x i).1

theorem Engine.stage (h : Engine l R β hc hκ hq hh D hN hs w r)
    {V : Panel A X S} (hv : Tame l R (following q) q V)
    (hsym : ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, Valid β (q s (i+1)) (V s x i).1)
    (n : ℕ) : Stage l R β hc hκ hq hh D hN hs w r n V := by
  obtain ⟨j,t,hj,hv⟩ := hv
  refine ⟨2*j,max 4 t+1,by omega,fun k hk => ?_⟩
  obtain ⟨p,hp,d₀,hd₀,γ₁,hγ₁,h⟩ := h.price k j hk hj
  obtain ⟨e,he,hv⟩ := hv p hp
  let d := min d₀ (e/2)
  have hd : 0 < d := lt_min hd₀ (half_pos he)
  have hde : 2*d ≤ e := by linarith only [show d ≤ e/2 from min_le_right _ _]
  refine ⟨d,hd,e,he,fun γ₀ hγ₀ => ?_⟩
  obtain ⟨γ,hγ,hsmall⟩ := exists_between (lt_min hγ₀ hγ₁)
  obtain ⟨B,hB,hb⟩ := hv γ hγ
  obtain ⟨C₁,h₁,C₂,h₂,C₃,h₃,hc'⟩ :=
    h d hd (min_le_left _ _) γ ⟨hγ,(lt_min_iff.mp hsmall).2⟩ (max 4 t) (le_max_left _ _)
  have ho := overhead_pos hB γ
  refine ⟨γ,⟨hγ,(lt_min_iff.mp hsmall).1⟩,B,hB,C₁*overhead B γ,mul_pos h₁ ho,
    C₂*overhead B γ,mul_nonneg h₂ ho.le,C₃*overhead B γ,mul_pos h₃ ho,?_⟩
  filter_upwards [hb,hc',hsym] with s hb hs' hf
  obtain ⟨ht,hw⟩ := hs'
  refine ⟨ht,fun x hx => ⟨hw.run hx hp hB hγ hde (hf x hx) ?_ n,fun i hi =>
    (hb x hx i hi).field.mono hp le_rfl le_rfl⟩⟩
  exact fun i hi => (hb x hx i hi).mono le_rfl le_rfl (le_max_right _ _) le_rfl le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
