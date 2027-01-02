module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the small radius after fixing the depth multiplier. The length and spatial cutoff bounds are independent of that multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee

open Filter Real Network
open Meet (window PositiveScale depth)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {l : Filter ℕ} {w W : ℕ → ℝ} {T : ℕ → ℕ} {D B : ℕ}
    {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {α Z : ℝ} {u : Contact.Words t}

def small (D : ℕ) : ℝ := (D+1:ℝ)⁻¹

theorem small_mem (D : ℕ) : small D ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨by unfold small; positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

theorem time (hw : PositiveScale l w) (hD : 1 ≤ D) :
    ∀ᶠ s in l, 1 ≤ window w s ∧ window w s ≤ depth w D s ∧
      small D * depth w D s ≤ window w s := by
  filter_upwards [hw.large,hw.upper_depth D] with s hs ht
  refine ⟨hs,(le_mul_of_one_le_left (zero_le_one.trans hs)
    (Nat.one_le_cast.mpr hD)).trans (Meet.lower_depth ..),?_⟩
  exact (inv_mul_le_iff₀ (by positivity : 0 < (D+1:ℝ))).mpr ht

theorem visiting (hw : PositiveScale l w) (hr : Meet.Weight.Room l w W T) (hD : 1 ≤ D) :
    Tendsto (fun s => (s,depth w D s)) l (TreeJet.late l T) :=
  tendsto_inf.mpr ⟨tendsto_id.prodMk (Whitney.Read.depth_top hw hD),
    tendsto_principal.mpr (hr.interior D)⟩

theorem gap (hw : PositiveScale l w) {σ : ℝ} (hs : 1 ≤ σ) (k : ℕ) :
    ∀ᶠ s in l, (200:ℝ)^(2*(k+1)) ≤ exp (σ*window w s) :=
  (tendsto_exp_atTop.comp (hw.window_top.const_mul_atTop (zero_lt_one.trans_le hs))).eventually_ge_atTop _

theorem length {s j : ℕ} (hw : 1 ≤ window w s) (hZ : 1 ≤ Z)
    (ht : F.size t ≤ B*window w s) (hz : (u.card:ℝ) ≤ Z*F.size t) :
    (((Contact.marks b t j u).length + 1:ℕ):ℝ) ≤ (Z*B+1)*window w s := by
  rw [Contact.marks_length,Nat.cast_add,Nat.cast_one,add_mul,one_mul,mul_assoc]
  exact add_le_add (hz.trans (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hZ))) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee
end
