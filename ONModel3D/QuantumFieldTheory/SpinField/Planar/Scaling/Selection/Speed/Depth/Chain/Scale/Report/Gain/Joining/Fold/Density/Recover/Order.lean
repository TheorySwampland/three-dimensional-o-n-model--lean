module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Intermediate.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Basis

/-! Take one order and one polynomial degree for every basis direction. Both choices precede the exponential precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual
open Critical
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Potential.Perturb (differential)
open Real (exp)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j e : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Potential.Directions p B)

variable [l.NeBot] (he : Tendsto e l g) (hW : Scope.Window l (Scope.scale j) (p.R ∘ e) (S ∘ e))

include he hW in
theorem order (k : ℕ) :
    ∃ r a : ℕ, 2 ≤ r ∧ ∀ M : ℕ, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i,
      Reverse.Cost (p.q (e s) (p.R (e s))) r a (exp (-(M:ℝ)*j s))
        (differential p.F (B i) (e s) x k (p.R (e s)) - d.T i (e s) x k (p.R (e s))) := by
  choose r a hr hu using fun i => Intermediate.result p (d.solved i)
    (B.orthonormal.norm_eq_one i).le he hW k
  refine ⟨max 2 (univ.sup r),univ.sup a,le_max_left ..,fun M => ?_⟩
  filter_upwards [eventually_all.mpr (fun i => hu i M)] with s hs x hx i
  exact (hs i x hx).mono (Real.exp_pos _).le
    ((le_sup (f := r) (mem_univ i)).trans (le_max_right ..))
    (le_sup (f := a) (mem_univ i)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
