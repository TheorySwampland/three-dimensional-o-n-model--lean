module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Seed
public import UniqueCFT.Analysis.Modular.Logarithm.Converse

/-! Absolute modular moments on every constant cut for one local
vector. Reflect the first finite cut to the opposite side, change the
null origin by inclusion, and return using the same half-sided path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x : E} {G : Ground E} {T s : ℝ}

theorem finite_iff (h : StandardAt M Ω) :
    FiniteForm (localSpace M Ω) x ↔ Bounded (sample Ω M) x :=
  ⟨sampled_of_finite h, fun hb => (finiteForm_standard (standard h.1 h.2) x).mpr
    (integrable_gap_of_angular _ _ ((sampled h x).mpr hb))⟩

variable (K : Kinematics G) (H : Shift G)

theorem side_finite_iff (hw : FiniteForm (network G (wedge s 0 0)) x) (a : ℝ) :
    FiniteForm (localSpace (side K H s a) G.vacuum) x ↔
      Bounded (intervals (Flow.conj (H.op s) K.system.cone) a) x := by
  rw [finite_iff (side_standard K H s a)]
  refine bounded_iff (base_path K).path (H.vacuum s) ?_ a
  apply sampled_of_finite (G.base.transport (H.vacuum s) rfl)
  rw [H.base]
  exact hw

theorem smaller (hT : 0 < T) (hs : 0 < s) (hst : s ≤ T)
    (hx : x ∈ network G (cone (vertical T)))
    (hW : FiniteForm (network G (wedge T 0 0)) x)
    (hw : FiniteForm (network G (wedge s 0 0)) x) :
    FiniteForm (localSpace (side K H s s⁻¹) G.vacuum) x := by
  have h₀ := (side_finite_iff K H hW _).mp (seed K H hT hx hW le_rfl)
  have h₁ := (side_finite_iff K H hW _).mpr h₀.neg
  have h₂ : FiniteForm (localSpace (side K H s 0) G.vacuum) x := by
    rw [side_zero]
    exact hw
  have h₃ := h₂.between h₁ (localSpace_mono (side_anti K H s
    (neg_nonpos.mpr (inv_pos.mpr (mul_pos two_pos hT)).le)) _)
    (localSpace_mono (negative_compare K H hT hs hst) _)
  have h₄ := ((side_finite_iff K H hw _).mp h₃).neg
  rw [neg_neg] at h₄
  obtain ⟨n,hn⟩ := exists_nat_gt (s⁻¹ * (2*T))
  have hle : s⁻¹ ≤ (n:ℝ) * (2*T)⁻¹ :=
    by rw [← div_eq_mul_inv]; exact (le_div_iff₀ (mul_pos two_pos hT)).mpr hn.le
  exact ((side_finite_iff K H hw _).mpr (h₄.multiple n)).between h₂
    (localSpace_mono (side_anti K H s hle) _)
    (localSpace_mono (side_anti K H s (inv_pos.mpr hs).le) _)

include K H in
theorem constants (hT : 0 < T) (hx : x ∈ network G (cone (vertical T)))
    (hw : ∀ s > (0:ℝ), FiniteForm (network G (wedge s 0 0)) x) :
    Constants (network G) x := by
  intro c hc
  have hs := inv_pos.mpr hc
  have he := constant_side K H hs
  rw [inv_inv] at he
  unfold Admits network
  rw [← he]
  refine ⟨standard_space (side_standard K H _ _), ?_⟩
  have h : FiniteForm (localSpace (side K H c⁻¹ (c⁻¹)⁻¹) G.vacuum) x := by
    rcases le_total T c⁻¹ with ht | ht
    · exact seed K H hT hx (hw _ hs) ht
    exact smaller K H hT hs ht hx (hw _ hT) (hw _ hs)
  rwa [inv_inv] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
