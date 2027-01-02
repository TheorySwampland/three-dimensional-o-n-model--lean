module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Rear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Absorb
import Mathlib.Tactic.Ring

/-! The raw column estimate for a single physical level follows from
the adjacent-list estimate. Only the fixed outer weights are summed,
after the physical volume has been restored. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Finset Network Network.Flow
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (factor sector)
open Mark.Group (pattern)
open Eliminate (low averaged)
open Grade.Fixed (fold spread)
open Lag.Axis (observable list rear weight)
open scoped Classical

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {b : Mark.Book κ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    {F : Frame κ}
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V₀ : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V₀)
variable (q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal p))

open Filter WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (late late_high late_stage)
open Real (exp exp_pos)
open Lag (insertMarked)
open Lag.Axis (scale)

variable {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [Nonempty A] {k m : ℕ}
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Reference.Expansion ℕ A X}
    {μ : Fin 2 → A → ℝ} {g : Filter ℕ} {T : ℕ → ℕ}
    {V : ∀ (_ : ℕ) (j : ℕ), X → X → Recovery.Letter.Word A (j^2) → Direction}

theorem result (hP : B.fold = Frame.array (fold sp e q))
    (hS : B.spread = Frame.array (spread sp e q)) (he : F.ends = b.ends)
    (hd : b.right = averaged sp.system sp.orthogonal e d) (hm : F.period = width m)
    (hb : ∀ s i, TreeJet.Baseline U s i) (hμ : Cubic.Colored β μ)
    (hw : Cubic.Retained g T β U)
    (hV : ∀ᶠ z in late g T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → Fixed β k (V z.1 z.2 x y))
    (h : Close F b (fun s j u => insertMarked μ U s j u (V s j)) g T k) :
    Claim B b (fun s j u => insertMarked μ U s j u (V s j)) g T k := by
  obtain ⟨δ,hδ,ha⟩ := h
  have ht : ∀ᶠ z in late g T, z.2 ≤ T z.1 := Lag.Panel.late_bound
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [ha,hV,ht,late_high.eventually_ge_atTop 1,
    late_stage.eventually (hw.whole k (TreeJet.Layout.budget m 1)),
    late_high.eventually (Contact.close_room (half_pos hδ) (Lag.Cross.weight b))]
    with z hz hv ht hj hq hp x hx y hy c
  have hh : Lag.Cross.weight b * exp (-δ*z.2) ≤ exp (-(δ/2)*z.2) := by
    refine le_trans ?_ (mul_le_of_le_one_right (exp_pos _).le hp)
    rw [← mul_assoc,← Real.exp_add,mul_comm (Lag.Cross.weight b)]
    exact le_of_eq (by ring_nf)
  refine le_trans ?_ hh
  refine projected sp e q hP hS he hd (scale F 0 z.2)
    (fun u => PowerSeries.coeff k (insertMarked μ U z.1 z.2 u (V z.1 z.2) x y))
    (exp_pos _).le ?_ c
  intro a i w
  exact (compare hm hj (hb z.1 _) (hw.consistent z.1 _) hμ
    (hq z.2 (mem_Icc.mpr ⟨hj,ht⟩)) (hv x hx y hy) a b.unit w.val).trans_le
      (hz x hx y hy a i w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
