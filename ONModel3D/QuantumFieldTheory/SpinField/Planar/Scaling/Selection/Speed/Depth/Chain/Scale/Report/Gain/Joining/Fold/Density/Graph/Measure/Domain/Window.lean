module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Domain.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one fine depth for the enlarged geometric records of all relabelled diagrams in the observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain

open Critical Network Filter Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready)
open Survey (Index shell thickness extentBox)
open TreeJet.Layout (Placed Fits point diameter smallBox)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical Topology

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ}
    {m g j J j' : ℕ} {K : Channel (width m) A} {ρ : Spacing}
    {ε : ℝ} {t : F.Tone} {u : Words t} {v : List Signal.Mark} {y : Site}
local notation "β" => (width m : ℝ)

open Meet (PositiveScale depth window lower_depth)
variable {l : Filter ℕ} {w : ℕ → ℝ} {B W C : ℝ} {D : ℕ}

theorem room {z : ℝ} {i : ℤ} (hB : 0 ≤ B) (hC : 1 ≤ C) (hW : 1 ≤ W)
    (hD : 16*(C*(1+B)+B+1) ≤ D) (hj : (D:ℝ)*W ≤ j)
    (hz : 0 ≤ z) (hz' : z ≤ B*W) (hi : |(i:ℝ)| ≤ B*W) (he : (j':ℤ) = j+i) :
    Meet.Weight.start C z ≤ j/16 ∧ 15*j ≤ 16*j' ∧ j'+1 ≤ 4*j/3 := by
  have hw := zero_le_one.trans hW
  have hc := zero_le_one.trans hC
  have hd := (mul_le_mul_of_nonneg_right hD hw).trans hj
  have hl := Nat.ceil_lt_add_one (mul_nonneg hc (add_nonneg zero_le_one hz))
  have ht : C*(1+z) ≤ C*(1+B)*W := by
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hW hz') hc
  have ht' := mul_nonneg (mul_nonneg hc (add_nonneg zero_le_one hB)) hw
  have hp := mul_nonneg hB hw
  have hj₀ : 16 ≤ j := by
    exact_mod_cast (show (16:ℝ) ≤ j by linarith only [hW,hd,ht',hp])
  have he' : (j':ℝ) = j+(i:ℝ) := by exact_mod_cast he
  obtain ⟨ha,hb⟩ := abs_le.mp hi
  have hn : 16*j' ≤ 17*j := by
    exact_mod_cast (show (16:ℝ)*j' ≤ 17*j by linarith only [hd,he',hb,ht',hw])
  refine ⟨?_,?_,by omega⟩
  · unfold Meet.Weight.start
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [hd,hl,ht,hp,hW]
  exact_mod_cast (show (15:ℝ)*j ≤ 16*j' by linarith only [hd,he',ha,ht',hw])

theorem records (b : Book κ) (hm : F.period = β) (hb : b.unit.val ≤ 1)
    (hc : Meet.Mixing.Interior K) (hg : 0 < g) (hw : PositiveScale l w) (hB : 0 ≤ B) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth w D s
      ∀ t : F.Tone, F.size t ≤ B*window w s →
      ∀ i : ℤ, |(i:ℝ)| ≤ B*window w s → ∀ j' : ℕ, (j':ℤ) = j+i →
      ∀ u, Ready ε t j' u → ∀ (v : List Signal.Mark) (y : Site),
        ‖y‖ ≤ F.period^(4*j/3)/8 →
        Position K g j' ρ (marks b t j' u) (v.map (Reconcile.Shift.move y)) →
        Expense.Record K g (4*j/3) v := by
  obtain ⟨C,hC,h₀⟩ := labels (K := K) (ρ := ρ) (g := g) (ε := ε) (m := m) (b := b) hm hb
  obtain ⟨L,h₁⟩ := eventually_atTop.1 (record hc (F.period_gt.trans_eq hm) hg)
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (16*(C*(1+B)+B+1))] with D hD hD'
  filter_upwards [hw.large,(Whitney.Read.depth_top hw hD).eventually_ge_atTop L]
    with s hs ht j t hz i hi j' he u hu v y hy hv
  obtain ⟨hl,hh,hh'⟩ := room hB hC hs hD' (lower_depth w D s) (F.size_nonneg t) hz hi he
  rw [hm] at hy
  exact h₁ _ (ht.trans (by omega : j ≤ 4*j/3)) j' hh' v y hy hv.record
    (h₀ t j hl j' hh u hu v y hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Domain
end
