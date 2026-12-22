module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Window

/-! Sum over all oriented choices in the same finite volume. The upper bound stays linear in the nonnegative probe reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

variable {J : Type} [DecidableEq J] {S U : Finset J} {j : J}
    {Y : J → I} {L : (I → ℕ) → (I → ℕ) → ℝ}

open LeeYang.Truncation Projection

theorem tilted_nonneg (g : Graph I E) (hw : 0 ≤ w) (hq : 0 ≤ q)
    (p n : I → ℕ) (k : ℕ) : 0 ≤ tilted g w q p n k := by
  have ht : Nonneg q (base g) := fun p n r _ _ => Sector.tagged_nonneg g r p n
  exact div_nonneg (div_nonneg (ht.power hw _ _ _ q hq le_rfl)
    (vacuum_pos ..).le) (pairing_pos _).le

theorem mixed_nonneg (g : Graph I E) (hw : 0 ≤ w) (hq : 0 ≤ q)
    (Y : J → I) (S : Finset J) (k : ℕ) : 0 ≤ mixed g w k Y S q := by
  rw [mixed_signed]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => tilted_nonneg g hw hq _ _ _)
    (by positivity)

theorem mixed_bound [Nonempty I] (g : Graph I E) (hw : 0 ≤ w) (hq : 0 ≤ q)
    (Y : J → I) (hs : S.Nonempty) :
    WindowBound S.card (power g w q) (fun k => mixed g w k Y S q) := by
  have h : ∀ U ∈ S.powerset, WindowBound S.card (power g w q) (signed g w q Y S U) :=
    fun U hu => (signed_bound g hw q Y hs (Finset.mem_powerset.mp hu)).window
      (fun k => tilted_nonneg g hw hq _ _ k)
  simp_rw [mixed_signed,div_eq_inv_mul]
  exact (WindowBound.sum _ h).scale (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
