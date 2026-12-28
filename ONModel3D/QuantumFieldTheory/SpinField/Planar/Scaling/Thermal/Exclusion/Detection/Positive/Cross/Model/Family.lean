module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Sector

/-! All nonzero charges can use the same undivided set of vectors.
The choice of a positive lattice kernel is made only after the disk
operator and its zero-time columns have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model

open Filter
open Selection.Threshold (Fiber)
open Mixing (RegularHeat Order)
open Delete.Exterior (Motion System)
open Cross.Ratio (frame)
open Signed (Sector Label)

variable {ι Γ : Type*} [AddCommGroup Γ] {u : Ultrafilter ι} {N : ι → ℕ}
  {P : Fiber} [CompleteSpace P.E] {A : Frame P (u : Filter ι)} {G : Motion P}
  {b : ℝ} {J : ℕ} {Ω : P.E} {R : Label Γ → Requirement P (u : Filter ι) N}

theorem realize (H : Sector P Γ) (h : System A G N J b)
    (hn : Tendsto N (u : Filter ι) atTop) (hh : RegularHeat P) (ht : Current.BoundedTwist)
    (ho : ∀ k, Order P (H.charge k)) (hc : ∀ k, G.Charge (H.charge k) (H.adjoint k))
    (hu : ∀ k, terminal (H.charge k) (G.terminal 1) = P.ground (H.charge k))
    {S : Set P.E} (hs : ∀ k, P.ground (H.charge k) ∈ (Submodule.span ℝ S).topologicalClosure)
    (ha : ∀ k, ∀ v ∈ S, Admissible A G Ω (H.charge k) (R k) hn v) :
    Nonempty (H.Family (frame A G) R) :=
  H.realize hn (Ratio.positive G h.positive) ht hs
    (fun k v hv => (ha k v hv).data h hh (ho k) (hc k) (hu k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Model
end
