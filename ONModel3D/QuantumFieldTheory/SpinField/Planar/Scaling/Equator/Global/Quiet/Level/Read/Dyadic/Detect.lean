module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Atomic

/-! A local slit estimate in which only the clearance of the marked
points can deteriorate. Keep the cone angle and crossing margin fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic

open Metric Set Strong
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

@[expose] def Detects (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N S T : Set ℂ) (c : ℂ) (d b : ℝ), Refined.Transverse.Geometry N S T c d →
    ∀ g : Cut.Chart N c d b k, 1000*β*(1+g.cross.C) ≤ 1 → 1000*β*d ≤ g.cross.margin →
    ∀ (p : ℂ) (r : ℝ), 0 < r → ball c (2*d) ⊆ ball p r →
    ∀ u : ℝ, 1 ≤ u → ∀ Y ∈ (M (ball p r)).commutant, ‖Y‖ ≤ Real.exp u → ‖Y Ω‖ = 1 →
      chargeAt (Y Ω) (M N) (join (M N) (M T)) (M S) ≤
        ENNReal.ofReal (C * (1+|Real.log b|)^30 * u^30)

@[expose] def Regional (G : Ground H) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N : Set ℂ) (c : ℂ) (d b : ℝ) (g : Cut.Chart N c d b k),
    1000*β*(1+g.cross.C) ≤ 1 → 1000*β*d ≤ g.cross.margin →
    ∀ A B : Set ℂ, IsOpen A → A ⊆ closedBall c (d/4) → Disjoint N A →
      IsOpen B → DualAt (planeNet G.net) B → ball c (2*d) ⊆ B →
      let P := planeNet G.net (N ∩ ball c d)
      SlitBound (planeNet G.net B) G.vacuum P
        (join P (planeNet G.net (ball c d)).commutant) (planeNet G.net A)
        (C*(1+|Real.log b|)^3)

local notation "M" => planeNet G.net

theorem detects (m : Seamless M) (hc : Corner.Circles G) (hr : Regional G) :
    Detects M G.vacuum := by
  intro β hβ k
  obtain ⟨C,hC,hb⟩ := hr β hβ k
  have hc' := zero_lt_one.trans_le hC
  refine ⟨2*C,by positivity,?_⟩
  intro N S T c d b h g h₁ h₂ p r hp hi u hu Y hY he hn
  let : Nontrivial H := ⟨Y G.vacuum,0,fun h => by simp [h] at hn⟩
  have hs := hb N c d b g h₁ h₂ S _ h.open_left h.inner h.left isOpen_ball
    (Price.dual_disk m hc p hp) hi
  have hN := Strong.Opening.separate_frame m h.open_base isOpen_ball (Refined.Cell.disk m c g.size)
  have hT : M T ≤ (M (ball c d)).commutant :=
    m.planar.locality (disjoint_compl_left.mono h.outer ball_subset_closedBall)
  have hQ := join_le.mpr ⟨hN,hT.trans (le_join_right _ _)⟩
  refine (chargeAt_le_of_interval hn (m.planar.isotone (show N ∩ ball c d ⊆ N from inter_subset_left)) hQ
    (m.planar.locality h.left) hs.apart).trans (chargeAt_le fun F hf hF => ENNReal.ofReal_le_ofReal ?_)
  have hu' := zero_lt_one.trans_le hu
  have ha : u ≤ 4*(2*u)^16 := by
    have hh : (2*u)^1 ≤ (2*u)^16 :=
      pow_le_pow_right₀ (by linarith only [hu]) (by decide)
    rw [pow_one] at hh
    linarith only [hu,hh]
  have ht := hs.bound Y hY u hu (he.trans (Real.exp_le_exp.mpr ha)) F hf hF
  rw [hn,one_pow,mul_one] at ht
  rw [← Mix.gain_unit hn]
  refine (le_mul_of_one_le_left (Mix.gain_nonneg hf hs.nested (hs.separate hF) _) (one_le_pow₀ (n := 6) hu)).trans
    (ht.trans ?_)
  have hl : 1 ≤ 1+|Real.log b| := le_add_of_nonneg_right (abs_nonneg _)
  calc
    _ ≤ C*(1+|Real.log b|)^30 * (u^30+u^30) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) hc'.le)
      (add_le_add le_rfl (one_le_pow₀ hu)) (by positivity) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic
