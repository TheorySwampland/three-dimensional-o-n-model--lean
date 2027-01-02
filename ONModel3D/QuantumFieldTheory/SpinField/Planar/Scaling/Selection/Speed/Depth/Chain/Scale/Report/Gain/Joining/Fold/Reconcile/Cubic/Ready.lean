module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A ready word and every signed image fit the same physical cube. The
coordinate bound also applies to the comparison of nearby rounded sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Critical Finset Filter Reference Network PowerSeries
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Packet.Field.Symmetry (Compatible)
open Survey (Index shell thickness extentBox)
open TreeJet.Layout (budget extent_le)
open Contact (marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {j m G : ℕ} {K : Channel (width m) A} {μ : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {g : Filter ℕ} {T : ℕ → ℕ}
    {κ : Type} {F : Flow.Frame κ} {ε : ℝ}

theorem mark_bound (h : Expense.Record K G j w) (u : Signal.Mark) (hu : u ∈ w) :
    ‖u.1‖ ≤ (extentBox m j:ℝ) := by
  obtain ⟨i,rfl⟩ := List.get_of_mem hu
  exact mem_box_norm.mp (h.parcel.inside
    (Survey.included K _ w i (by simp [Survey.support])))

theorem coordinate_bound (h : Expense.Record K G j w) (u : Signal.Mark) (hu : u ∈ w) :
    ‖u.1‖ ≤ 12*(width m:ℝ)^(j+1) := by
  refine (mark_bound h u hu).trans ?_
  rw [extentBox,Nat.cast_mul,Nat.cast_pow,pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by
    push_cast
    linarith only [show (1:ℝ) ≤ width m from Nat.one_le_cast.mpr (width_pos m)]) (by positivity)

theorem fits_record (h : Expense.Record K G j w) : Fits m G j (Probe.size (budget m 1+3) j) w := by
  intro u hu
  have hx := mark_bound h u hu
  obtain ⟨i,rfl⟩ := List.get_of_mem hu
  refine ⟨(h.parcel.gaps.2.2.2 i).1,?_⟩
  have hj : 1 ≤ j := le_trans (by decide) h.large'
  have hd : ((w.get i).2.1:ℝ) ≤ extentBox m j := by
    apply Nat.cast_le.mpr
    exact (h.upper i).trans (Nat.mul_le_mul_right _ (by omega))
  have he : (3:ℝ) ≤ Real.exp (3*(j:ℝ)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [show (1:ℝ) ≤ j from Nat.one_le_cast.mpr hj]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul,Real.exp_add]
  exact le_trans (by linarith only [hx,hd] :
    ‖(w.get i).1‖ + 2*((w.get i).2.1:ℝ) ≤ (extentBox m j:ℝ) * 3)
    (mul_le_mul (extent_le m 1 hj) he (by norm_num) (Real.exp_pos _).le)

variable [Nonempty A]

local notation "P" => Profile.sample (fun i => Survey.panel K (shell m G (thickness 4 i)) μ) U

theorem Retained.ready (hr : Retained g T β U)
    (hc : Meet.Mixing.Interior K) (hk : Compatible β K) (hμ : Colored β μ)
    (b : Flow.Mark.Book κ) (hm : F.period = (width m:ℝ))
    (hb : b.unit.val ≤ 1) (he : 0 ≤ ε) (hg : 0 < G) (hε : 16 ≤ (G:ℝ)*ε) :
    ∃ D ≥ (1:ℝ), ∀ k : ℕ, ∀ᶠ s in g, ∀ j ≤ T s,
      ∀ t : F.Tone, Meet.Weight.start D (F.size t) ≤ j → ∀ w, Ready ε t j w →
      ∀ a : Group3, ∀ x, ∀ d ≤ k, coeff d (P s j ((marks b t j w).map (turnMark a)) x) =
        sign a (marks b t j w) * coeff d (P s j (marks b t j w) x) := by
  obtain ⟨D,hD,h⟩ := Expense.record b hm hc hb he hg hε
  refine ⟨D,hD,fun k => ?_⟩
  filter_upwards [hr.sample hc hk hμ (Nat.one_lt_cast.mp (F.period_gt.trans_eq hm)) hg k
    (budget m 1+3)] with s hs j hj t ht w hw
  have hy := h t j ht w hw
  exact hs j (mem_Icc.mpr ⟨le_trans (by decide) hy.large',hj⟩) _ (fits_record hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
