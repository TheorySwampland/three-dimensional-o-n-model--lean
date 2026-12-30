module

public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.Pulse.Cap
public import UniqueCFT.Entropy.WordMatrixUnit

/-! An inclusion covered by a single local opening. The same charge
bounds the change seen from a commuting test and the change on
commutants seen from a test inside the original algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q R X Y F D K : VonNeumannAlgebra H} {k l : ℝ≥0∞}

/-- A single bound for an inclusion and for its complementary inclusion. -/
structure Advance (Ω : H) (P Q Y : VonNeumannAlgebra H) (k : ℝ≥0∞) : Prop where
  mono : P ≤ Q
  apart : Apart P Y → Apart Q Y
  out : Apart P Y → chargeAt Ω P Q Y ≤ k
  inward : Y ≤ P → chargeAt Ω Q.commutant P.commutant Y ≤ k

theorem Advance.trans (a : Advance Ω P Q Y k) (b : Advance Ω Q R Y l) (v : Vacuum Ω) :
    Advance Ω P R Y (k+l) where
  mono := a.mono.trans b.mono
  apart := b.apart ∘ a.apart
  out h := (chargeAt_subadditive v.unit (b.apart (a.apart h)) a.mono b.mono).trans
    (add_le_add (a.out h) (b.out (a.apart h)))
  inward h := (chargeAt_subadditive v.unit (anti h) (anti b.mono) (anti a.mono)).trans
    ((add_le_add (b.inward (h.trans a.mono)) (a.inward h)).trans_eq (add_comm _ _))

/-- Removing an internal finite matrix factor preserves a cover by a
commuting opening. -/
private theorem factor_cover (hf : Factor F) (hf₀ : F ≤ P) (hx : Apart X F)
    (he : Q ≤ join P X) : cap Q.commutant F ≤ join (cap P.commutant F) X := by
  have h₁ := (hf.closedOver (show Apart P.commutant F from anti hf₀)).rejoin
  rw [VonNeumannAlgebra.commutant_commutant] at h₁
  have h₂ := hf.closedOver ((cap_apart P.commutant F).join_left hx)
  refine (cap_anti (anti he) F).trans_eq ?_
  rw [cap,commutant_join,VonNeumannAlgebra.commutant_commutant,
    show join P X = join (join (cap P.commutant F) X) F by
      rw [join_assoc,join_comm X,← join_assoc,h₁]]
  exact h₂

private theorem side (v : Vacuum Ω) (hx : Approximable X)
    (hD : D ≤ P) (hK : P ≤ K.commutant) (hxK : X ≤ K)
    (hY : Apart K Y) (ha : Apart P Y) (he : Q ≤ join P X) :
    chargeAt Ω P Q Y ≤ chargeAt Ω D K.commutant X := by
  have hp : Apart P X := hK.trans (anti hxK)
  have hy := hY.mono hxK le_rfl
  refine (chargeAt_le_of_interval v.unit le_rfl he ha (ha.join_left hy)).trans ?_
  refine (FiniteChain.info_le v.finite v.unit (adjoins Ω) hx hp.symm hy ha).trans ?_
  exact chargeAt_le_of_interval v.unit hD (join_le.mpr ⟨hK,hY.symm⟩) hp (anti hxK)

/-- A local aperture with a lower and an upper box pays for either change.
No approximation of the testing algebra is required. -/
theorem advance (v : Vacuum Ω) (hx : Approximable X)
    (hD : D ≤ P) (hK : P ≤ K.commutant) (hxK : X ≤ K)
    (hY : Apart K Y) (hd : Apart D Y) (hm : P ≤ Q) (he : Q ≤ join P X)
    (hk : chargeAt Ω D K.commutant X ≤ k) : Advance Ω P Q Y k := by
  refine ⟨hm,fun ha => (ha.join_left (hY.mono hxK le_rfl)).mono he le_rfl,
    fun ha => (side v hx hD hK hxK hY ha he).trans hk,fun hy => ?_⟩
  refine chargeAt_le fun F hf hfy => ?_
  have hf₀ := hfy.trans hy
  have h₁ : D ≤ cap P.commutant F := by
    rw [cap,commutant_join,VonNeumannAlgebra.commutant_commutant]
    exact le_meet.mpr ⟨hD,hd.mono le_rfl hfy⟩
  have h₂ : cap P.commutant F ≤ K.commutant := by
    have h₃ := anti (le_join_left P.commutant F)
    rw [VonNeumannAlgebra.commutant_commutant] at h₃
    exact h₃.trans hK
  have h₃ := factor_cover hf hf₀ (hY.mono hxK hfy) he
  rw [← v.recovery.factor_charge hf (anti hm) (anti hf₀),
    ← v.recovery.factor_dual v.purity hf (anti hm) (anti hf₀)]
  exact (side v hx h₁ h₂ hxK (hY.mono le_rfl hfy) (cap_apart P.commutant F) h₃).trans hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
