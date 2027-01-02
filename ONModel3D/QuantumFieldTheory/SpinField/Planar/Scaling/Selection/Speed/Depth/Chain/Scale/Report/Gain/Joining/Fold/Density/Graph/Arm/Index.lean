module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Shells

/-! Each term of the backward expansion uses the original sphere,
the lower endpoint one step below the first intervening wall, and
the true local Gram at that lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open Reconcile
open scoped Classical

variable {κ Ω : Type} {F : Frame κ} {i n l : ℕ} {g : Sphere}

theorem intermediate (F : Frame κ) (g : Sphere) {j l : ℕ} (hj : j ≤ l) :
    Book.sphere F.ratio (F.sink l g) j = F.sink (l-j) g := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.ratio.val^(-(l:ℤ)) * g.2.val * F.ratio.val^j =
    F.ratio.val^(-((l-j:ℕ):ℤ)) * g.2.val
  rw [← zpow_natCast,mul_right_comm,← zpow_add₀ F.ratio.property.ne',
    show -(l:ℤ) + j = -((l-j:ℕ):ℤ) by omega]

variable [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {b : Book κ} {S : Relay.System Ω κ} {V : Leg → Ω → Direction}

def Mounted (b : Book κ) (F : Frame κ) (S : Relay.System Ω κ) (V : Leg → Ω → Direction)
    (g : Sphere) (n : ℕ) : Prop :=
  ∀ i < n, Realized b S V (F.sink (n-i) g) i

theorem Mounted.base (h : Mounted b F S V g n) (hn : i+1+l = n) :
    Realized b S V (F.sink (l+1) g) i := by
  have hh := h i (by omega)
  rwa [show n-i = l+1 by omega] at hh

theorem Mounted.between (h : Mounted b F S V g n) (hn : i+1+l = n) :
    ∀ j < l, Realized b S V (Book.sphere F.ratio (F.sink l g) j) (i+1+j) := by
  intro j hj
  rw [intermediate F g hj.le,show l-j = n-(i+1+j) by omega]
  exact h _ (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
