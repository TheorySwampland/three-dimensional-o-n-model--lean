module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Advance
import UniqueCFT.Entropy.Pulse.Charge

/-! Splitting two openings across a line gives four charges. The openings
on the interior side are paid for by the complementary inclusion. The
other two terms use the advance on the original side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q R X Y L N D : VonNeumannAlgebra H} {k : ℝ≥0∞}

/-- The four charges for disjoint changes with an interior and an exterior
part on either side. The interior parts of the openings are X and Y. -/
theorem charge_four (v : Vacuum Ω) (hy : (spatialGain Ω).test Y)
    (hl : Approximable L) (hr : Approximable R)
    (hl₀ : L ≤ N) (hr₀ : R ≤ N)
    (he : D = cap (join N X) Y)
    (he₁ : join D X = (join N Y).commutant) (he₂ : join D Y = (join N X).commutant)
    (he₃ : join (join D X) Y = N.commutant)
    (a : Advance Ω N (join N X) Y k) (b : Advance Ω N (join N X) R k)
    (c : Advance Ω N (join N Y) L k)
    (d : Advance Ω N.commutant (join N.commutant L) R k) :
    chargeAt Ω D (join D (join X L)) (join Y R) ≤ k + k + (k + k) := by
  have h₀ : Y ≤ N.commutant := (le_join_right _ _).trans_eq he₃
  have h₁ : join D X ≤ N.commutant := (le_join_left _ _).trans_eq he₃
  have h₂ : Apart (join D X) Y := he₁.le.trans (anti (le_join_right _ _))
  have h₃ : Apart (join D X) L := h₁.trans (anti hl₀)
  have h₄ : Apart (join D X) R := h₁.trans (anti hr₀)
  have h₅ : Apart Y L := h₀.trans (anti hl₀)
  have h₆ : Apart Y R := h₀.trans (anti hr₀)
  have h₇ : Apart (join N.commutant L) R := d.apart (anti hr₀)
  have h₈ : Apart L R := h₇.mono (le_join_right _ _) le_rfl
  have ty := spatial_approximable hy
  have ca : chargeAt Ω D (join D X) Y ≤ k := by
    have hp : Apart N Y := Apart.symm h₀
    have hv : chargeAt Ω (cap (join N X) Y) (cap N Y) Y ≤ chargeAt Ω N (join N X) Y :=
      v.dual (le_join_left _ _) (a.apart hp) hy
    rw [he₁,he]
    exact hv.trans (a.out hp)
  have cb : chargeAt Ω (join D Y) (join (join D X) Y) R ≤ k := by
    rw [he₂,he₃]
    exact b.inward hr₀
  have cc : chargeAt Ω (join D X) (join (join D X) L) Y ≤ k := by
    refine (FiniteChain.info_le v.finite v.unit (adjoins Ω) hl h₃.symm h₅.symm h₂).trans ?_
    rw [he₃,he₁]
    exact c.inward hl₀
  have cd : chargeAt Ω (join (join D X) Y) (join (join (join D X) L) Y) R ≤ k := by
    rw [join_assoc (join D X) L,join_comm L Y,← join_assoc,he₃]
    exact d.out (anti hr₀)
  rw [← join_assoc, v.charge_inclusion (le_join_left D X) (le_join_left _ L)
    ((h₂.join_left h₅.symm).join_right (h₄.join_left h₈))
    (v.recovery.join_approximable ty hr h₆),
    v.recovery.split v.unit v.finite (adjoins Ω) (le_join_left D X) h₂ h₄ h₆ ty hr,
    v.recovery.split v.unit v.finite (adjoins Ω) (le_join_left (join D X) L)
      (h₂.join_left h₅.symm) (h₄.join_left h₈) h₆ ty hr]
  exact add_le_add (add_le_add ca cb) (add_le_add cc cd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
