module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Wider
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the same homogeneous prediction at the origin and each neighboring center using a common sheet of physical local weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open Reference Meet Filter Real
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {B M k : ℕ} {D H : ℝ}

variable [MeasurableSingletonClass A] {hq : ∀ s i S y, 0 < entries (q s i) S y}

def Paired (l : Filter ℕ) (a : ℕ → ℝ) (T : ℕ → ℕ)
    (q : ℕ → ℤ → Letters A) (hq : ∀ s i S y, 0 < entries (q s i) S y)
    (U : ℤ → Reference.Expansion ℕ A X) (k : ℕ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∃ H ≥ (0:ℝ), ∀ M : ℕ, ∀ᶠ s in l,
    ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ T s → (i+1).natAbs ≤ T s →
    ∀ x : X, ‖x‖ ≤ 1 →
      let N := ⌈exp (B*window a s)⌉₊
      let p := table (q s i) (hq s i) (box (4*N))
      ∃ W : Sheet N A → Direction, (∀ y, constantCoeff (W y) = 1) ∧
        BoundedJet p k 16 (exp (H*window a s)) W ∧
        BoundedJet p k 8 (exp (H*window a s))
          (fun y => (project univ p.mass (Lattice.curtain N) W y)⁻¹) ∧
        ∀ e : Site, ‖e‖ ≤ 1 → Settles (q s i) (hq s i) (U i) s k x e N W (a s^M)

set_option maxHeartbeats 800000 in
theorem omitted (ha : PositiveScale l a) (hh : ∀ s i, Homogeneous (q s i))
    (hz : BaseRow l T q U) (h : Integrability.Whole l a T q U)
    (hp : Paired l a T q hq U k) (hl : ∀ j < k, Lattice.Close l a T U j) :
    Lattice.Omitted l a T q U k := by
  intro B M hB
  obtain ⟨D,hD,hd⟩ := row_bound ha hq hz h (B+1) k
  obtain ⟨H,hH,he⟩ := hp B hB
  obtain ⟨b,hb⟩ := width_price ha k M hD hH
  filter_upwards [shifted_square ha hq hh hd,previous_orders ha hl B b,he (M+1),hb]
    with s hs ht hu hv i hi h₁ h₂ x hx v hv'
  obtain ⟨W,hW,hw,hw',hw''⟩ := hu i hi h₁ h₂ x hx
  obtain ⟨R,hR,hr⟩ := hv
  refine actual_restore (U i) s x (hq s i) (hh s i) hR (hw'' v hv')
    (hw'' 0 (by simp)) hW hw hw' ?_ ?_ hr
  · intro j hj w h'
    apply hs i hi h₁ h₂ x hx j hj
    rcases h' with rfl|rfl
    · exact hv'
    simp
  exact fun j hj g hg => ht i hi h₁ h₂ x hx j hj g hg v hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
