module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Column.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Joint

/-! Calibrate every leg of the finite rear list, preserving the common
original parent product for comparison with a second calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column

open Critical Reference TreeJet WordJet Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Exchange.Cost (Rate)
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site}
    {m j k n : ℕ} {Q : Model (↥S → A)} {U : Set Site}
    {K : Channel (width m) A} {p : Rate k} {F G : (↥S → A) → Direction}

open Reconcile.Shift (Scene Parent Calibrated rings direct previous word)
open Survey (extentBox)
open TreeJet.Layout (diameter outer)

variable [Nonempty A] {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] {s n₀ P : ℕ} {ρ : Spacing}
    {u v : ι → Signal.Mark} {hc : Meet.Mixing.Interior K}
    {E : ℤ → Expansion ℕ A X} {hb : Baseline E s (-(j:ℤ))}
    {lab : Fin 2 → A → ℝ} {x : X}

omit [Fintype ι] [DecidableEq ι] [Nonempty A] in
theorem supports (h : Scene m j n₀ ρ u) :
    ∀ i, (u i).1 ∈ box (extentBox m j) := fun i => (h.place i).position.point

def region (m j : ℕ) (ρ : Spacing) (u : ι → Signal.Mark) :=
  ⋃ i, (outer m j (diameter ρ (u i)) (u i).1 : Set Site)

def parent (hc : Meet.Mixing.Interior K) (hu : Scene m j n₀ ρ u) (hv : ∀ i, Parent m (u i) (v i))
    (lab : Fin 2 → A → ℝ) (E : ℤ → Expansion ℕ A X) (s : ℕ) (x : X) :=
  ∏ i, report (Entry.sample K (0,{(v i).1}) (((hu.place i).at_parent (hv i)).actual hc).letter.within)
    (previous lab E s j x (v i))

set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 1024

omit [Nonempty A] in
theorem calibrate (h : Calibrated (j := j) hc hb lab x p n₀ P ρ)
    (hu : Scene m j n₀ ρ u) (hv : ∀ i, Parent m (u i) (v i))
    (hd : Disjoint (region m j ρ u) U) (hn : Fintype.card ι ≤ j) :
    Nonempty (Forecast K (table hb (box (extentBox m j)) x) U p (Fintype.card ι) j
      (word lab E s j x u (supports hu)) (parent hc hu hv lab E s x)) := by
  have hp : Entry.Family K j (Entry.cost 1 j) (box (extentBox m j))
      (region m j ρ u) (rings m j ρ u) :=
    ⟨fun i => ((hu.place i).position.packet hc).mono (fun _ hz => Set.mem_iUnion.mpr ⟨i,hz⟩) le_rfl,
      (hu.family hc).apart⟩
  choose a b ht hf using fun i => h.point (hu.place i) (hv i)
  refine ⟨⟨_,hp.read,_,hd,hp.bundle (Nat.mul_le_mul_right _ hn),
    (fun y => ∏ i, a i (y i)),(fun y => ∏ i, b i (y i)),?_⟩⟩
  have he : word lab E s j x u (supports hu) = ∏ i,
      report (Expense.pointKernel A ⟨(u i).1,(hu.place i).position.point⟩)
        (direct lab E s j x (u i)) := by
    funext y
    simp only [Shift.word,Finset.prod_apply,Expense.point_report]
  rw [he]
  exact joint (h.late.bounds.size.trans h.late.bounds.room) h.late.bounds.size
    h.late.bounds.small h.late.bounds.order hu.apart ht hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection.Column
end
