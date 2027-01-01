module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Remote
import Mathlib.Tactic.Positivity

/-! A common scalar jet records the change of magnetic units
at every shell. The marked operator decays in norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link

open Network Network.Flow Module Finset
open Flow.Slot (Room Mass price point)
open Flow.Mark (Book Space gram panel)
open Flow.Mark.Book (Remote)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
    {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}

local notation "J" => Jet ℂ n
local notation "Q" => Flow.Slot.Local F q
local notation "E" => Values n (Mass F q)


open Radial (atom graded fast)
open Initial.Window (shrink)

variable (h : Room F q η γ)

def zoom (k : ℕ) : Mass F q →L[ℝ] Mass F q := γ^k • shrink h k

theorem zoom_pull (k : ℕ) (f : Table.Map Q) :
    ∃ g, ∀ x, N.eval _ (zoom h k x) f = N.eval _ x g := by
  obtain ⟨g,hg⟩ := Initial.Window.shrink_tested h k f
  dsimp only at hg
  exact ⟨γ^k • g,fun x => by rw [zoom,_root_.smul_apply,map_smul,
    _root_.smul_apply,hg,map_smul]⟩

theorem arm_pull (k : ℕ) (f : Table.Map Q) :
    ∃ g, ∀ x, N.eval _ (h.advance k x) f = N.eval _ x g := by
  exact ⟨N.pull (Flow.Slot.armLabel h.fit h.upper h.lower k)
    (Flow.Slot.Room.multiplier k) (Flow.Slot.measurable_armLabel _ _ _ k)
    (Flow.Slot.Room.measurable_multiplier k) (Flow.Slot.Room.budget_nonneg F k)
    (h.multiplier_le k) f,fun _ => rfl⟩

theorem arm_decay : fast h.advance := by
  let C := F.ratio.val^3 * max 1 F.cost * Real.exp 2
  refine ⟨4,by norm_num,C,fun k => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h.advance_norm k) (by positivity : 0 ≤ (4:ℝ)^k)).trans ?_
  change C*(1/4)^k*4^k ≤ C
  rw [mul_assoc,← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (4:ℝ) ≠ 0),one_pow,mul_one]

theorem marked_pure (c : J) (k : ℕ) (x : Q) :
    graded c (k+1) (h.advance k) (atom (priceAt F q η) (1,x)) =
    Power.pure ((γ • c)^(k+1)) (point η (Flow.Slot.armLabel h.fit h.upper h.lower k x)) := by
  change graded c (k+1) _ (Power.pure 1 (point η x)) = _
  rw [Radial.graded_pure,mul_one,Flow.Slot.Room.advance_point,smul_pow]
  funext i
  rw [Power.pure,Power.pure,map_smul,smul_eq_mul,smul_smul,mul_comm]

theorem raw_pure (c : J) (k : ℕ) (x : Q) :
    graded c k (zoom h k) (atom (priceAt F q η) (1,x)) =
    Power.pure ((γ • c)^k) (point η (Initial.Window.reduced h k x)) := by
  change graded c k _ (Power.pure 1 (point η x)) = _
  rw [Radial.graded_pure,mul_one,zoom,_root_.smul_apply,Initial.Window.shrink_point,smul_pow]
  funext i
  rw [Power.pure,Power.pure,map_smul,smul_eq_mul,smul_smul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Link
end
