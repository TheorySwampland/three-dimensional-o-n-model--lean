module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Admission

/-! An exact scale change. Clear the complex vacuum and reassemble all remaining components as a new gas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I X A : Type*} [CommRing A] [Algebra ℂ A] {G : Gas I} {H : Gas (Atom I)}
    {rank : I → ℕ} {a : I → ℂ} {U : I → Finset X} {N : X → Finset X} {m : I → ℕ}
    {s : Finset I} {B : ℝ}

def next (H : Gas (Atom I)) (G : Gas I) (s : Finset I) :=
  pieces H (atoms G s)

def activity (G : Gas I) (rank : I → ℕ) (s : Finset I) (a : I → ℂ) (V : I → A) :=
  part G s (entry G rank a V)

theorem Tracks.regroup (h : Tracks G H) (rank : I → ℕ) (s : Finset I) (a : I → ℂ) (V : I → A) :
    residual G rank s a V = (blocks H).partition (activity G rank s a V) (next H G s) := by
  rw [expansion]
  refine Vacuum.regroup H _ _ (part_empty ..) fun _ _ _ _ hd => ?_
  refine Eq.trans ?_ (h.product hd s (entry G rank a V))
  apply congrArg (part G s (entry G rank a V))
  ext
  simp only [mem_union]

theorem Local.transfer (h : Local G s U N m B a) (hr : Set.InjOn rank ↑s)
    (ht : Tracks G H) (V : I → A) :
    G.partition V s = Complex.exp (value G rank a s) •
      (blocks H).partition (activity G rank s a V) (next H G s) := by
  rw [h.factor hr,ht.regroup,exponential hr h.reserve.small]

theorem Local.advance (h : Local G s U N m B a) (hr : Set.InjOn rank ↑s)
    (ht : Tracks G H) (V : I → A) (φ : A →ₗ[ℂ] ℂ) (F : A) :
    let Z := (blocks H).partition (activity G rank s a V) (next H G s)
    (φ (G.partition V s) ≠ 0 ↔ φ Z ≠ 0) ∧
    φ (F * G.partition V s) / φ (G.partition V s) = φ (F * Z) / φ Z := by
  dsimp only
  rw [← ht.regroup]
  exact ⟨h.nonzero hr _ _,h.ratio hr _ _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
