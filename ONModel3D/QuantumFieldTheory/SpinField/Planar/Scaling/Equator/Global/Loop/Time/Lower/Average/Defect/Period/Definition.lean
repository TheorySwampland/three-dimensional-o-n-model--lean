module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Atlas.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Trial

/-! The finite defect estimate on the growing square periods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open Filter UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Light.Slab (Cancellation)
open Light.Slab.Angular (sectionAt edgeNeighbourhood matrixPeriod)
open Duality (trial)
open scoped Matrix.Norms.L2Operator

/-- The finite estimate has no dependence on the choice of infinite-volume state. -/
def Estimate : Prop :=
  ∀ H : ℕ, 0 < H → ∃ J : ℕ, 0 < J ∧ ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∀ C : ℕ, 0 < C → ∃ M : ℕ,
      ∀ {g : Layout} {s₀ m : ℕ} {r : ℝ} {B E : Finset Sweep.Site},
        g.Fits J K s₀ C M r m B E →
        ∀ s t : Finset Bit, s.image Prod.fst ⊆ B → t.image Prod.fst ⊆ E →
          ∀ᶠ j : ℕ in atTop,
            ∀ a c : ℕ+, g.d.val+a.val = 2*2^j*g.s.val →
              g.u.val+c.val = 2*2^j*g.s.val →
              Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(edgeNeighbourhood (s.image Prod.fst))) →
              Set.InjOn (sectionAt (Duality.Atlas.point g a c)) (↑(t.image Prod.fst)) →
              ∀ᶠ n : ℕ in atTop,
                ∀ (hs : ∀ x ∈ s, x.2 < n) (ht : ∀ x ∈ t, x.2 < n)
                  (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ),
                  ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
                  ∀ p : (ℤ → ℂ) →ₗ[ℂ] ℂ, Cancellation m H p →
                    let A := Light.Slab.Flat.layer n (g.d+a) (g.u+c)
                    ‖trial A (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) hs X)
                      (matrixPeriod (sectionAt (Duality.Atlas.point g a c)) ht Y) p m g.L‖ ≤
                      ‖A‖^(4*g.L)*Real.exp (-(m:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
