module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Repriced

/-! When two priced tables have the same word values, lowering the slot prices preserves every tested free row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Function Finset Network Network.Flow
open Slot (Mass Room point)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Letter.Period.Magnetic.Initial (product_tested Tested Separate)
open Symmetry.Cube (probe)
open Report (zone)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η θ : Wide}
    (hw : η.val ≤ θ.val)

local notation "R" => reprice (F := F) (le_refl u) hw

theorem reprice_layout {k : ℕ} (P : Placement.Layout F u u k)
    (ha : 1 ≤ F.protect) (hu : u < 1/2) (Y : Fin k → Mass F u) :
    R (P.product θ ha hu Y) = P.product η ha hu (R ∘ Y) := by
  refine N.ext fun T => ?_
  let f := fun X => N.eval _ (R (P.product θ ha hu X)) T
  let z := fun X => N.eval _ (P.product η ha hu (R ∘ X)) T
  have hl : Separate f := by
    obtain ⟨U,hU⟩ := reprice_tested (le_refl u) hw T
    intro X i
    simp only [f,hU]
    exact product_tested P θ ha hu X i U
  have hr : Separate z := by
    intro X i
    have he (a : Mass F u) : R ∘ update X i a = update (R ∘ X) i (R a) := by
      funext j
      by_cases e : j = i <;> simp [e]
    obtain ⟨U,hU⟩ := product_tested P η ha hu (R ∘ X) i T
    obtain ⟨V,hV⟩ := reprice_tested (le_refl u) hw U
    exact ⟨V,fun a => by dsimp only [z]; rw [he]; exact (hU _).trans (hV a)⟩
  refine separate_eq θ hl hr ?_ Y
  intro x
  have he : R ∘ (point θ ∘ x) = point η ∘ x :=
    funext fun i => reprice_point (le_refl u) hw (x i)
  dsimp only [f,z]
  rw [he]
  simp only [Function.comp_def]
  rw [P.product_point,P.product_point,reprice_point]
  rfl

variable (h : Room F u η γ) (h' : Room F u θ γ) {o o' : F.Tables}
    (hs : Flow.value F.cost F.period_pos o η.width = Flow.value F.cost F.period_pos o' θ.width)

include hs in
theorem reprice_probe (O : Family) (x : Mass F u) :
    probe h o O (R x) = probe h' o' O x := by
  have ht : Tested (fun z => probe h o O (R z)) :=
    reprice_tested (le_refl u) hw (Slot.readAt h.fit.one h.upper η O o (F.slice o η.width))
  have hv : Tested (probe h' o' O) := ⟨_,fun _ => rfl⟩
  refine congrFun (ht.ext_point θ hv fun w => ?_) x
  rw [reprice_point,probe,probe,Slot.pairing_point,Slot.pairing_point,F.put_slice,F.put_slice,hs]
  rfl

include hs in
theorem reprice_row {A : Type} {m : ℕ} {t : ℝ} (b : Gap.Physical.Block F m u t)
    (O : Family) (Y : A → Mass F u) :
    Gap.Array.row (b.test η h.fit.one (probe h o O)) (fun _ => R ∘ Y) =
      Gap.Array.row (b.test θ h'.fit.one (probe h' o' O)) (fun _ => Y) := by
  funext w
  let Z := Y ∘ w ∘ (zone m t).equivFin.symm
  change probe h o O (b.layout.product η h.fit.one b.small (R ∘ Z)) =
    probe h' o' O (b.layout.product θ h.fit.one b.small Z)
  rw [← reprice_layout hw b.layout h.fit.one b.small Z,reprice_probe hw h h' hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
