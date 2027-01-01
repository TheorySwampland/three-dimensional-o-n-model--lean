module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Read

/-! Read a placement against any table germ, and use affine invariance to compare shrinkings of its individual point inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open Flow.Slot (point)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Magnetic.Germ (formal specialize)
open Initial.Place (Invariant act)
open Mark.Tree (nodes)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Z : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)

theorem scalar_germ {t : (ι → ℝ) → Table.Map (Flow.Slot.Local F u)}
    (ht : AnalyticAt ℝ t 0) (x : Mass F u) :
    scalar (tap (expand hn ψ t)) x =
      specialize ψ (formal (fun z => N.eval _ x (t z))) :=
  evaluate_expand hn ψ ht (N.eval _ x)

variable {η : Wide}
    {t : Values n (Table.Map (Flow.Slot.Local F u))}
    {R : Family → Jet ℂ n}

def Reflects (η : Wide) (t : Values n (Table.Map (Flow.Slot.Local F u)))
    (R : Family → Jet ℂ n) : Prop :=
  ∀ w : Flow.Slot.Local F u, scalar (tap t) (point η w) = R w.val

theorem Reflects.compare (ht : Reflects η t R) (hR : Initial.Place.Invariant F R)
    {a b : Flow.Slot.Local F u} (τ : Sphere)
    (h : (nodes a.val).image (act τ) = nodes b.val) :
    scalar (tap t) (point η a) = scalar (tap t) (point η b) := by
  rw [ht a,ht b]
  exact hR τ a.val b.val ⟨a.property.1,a.property.2.1⟩
    ⟨b.property.1,b.property.2.1⟩ h


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
