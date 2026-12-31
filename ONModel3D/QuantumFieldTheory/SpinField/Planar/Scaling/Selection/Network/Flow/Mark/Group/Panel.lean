module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase

/-! The unmarked panel on stationary coefficients restricts exactly to the invariant radial chart. This precedes, and is independent of, the complementary recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group

open Eliminate (low Label averaged)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Critical Matrix
open scoped Classical

variable {κ ι J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ] [Fintype ι]
    {Q : FieldLaw 2} {Δ : ℝ} (s : Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    {b : Book κ} {F : Frame κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {c : κ → Label b.lo b.hi →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    (he : F.ends = b.ends) (hc : b.left = averaged s.system s.orthogonal e c)
    (hr : b.right = averaged s.system s.orthogonal e d)
    (hd : ∀ y, gram F L (D y) = y)
local notation "S" => coeff J (Invariant.spread s e u)
local notation "P" => coeff J (Invariant.fold s e u)

include he hc

theorem panel_column (v : ι → J) (g : Group3) :
    action J g ((panel F L D hd).F (S *ᵥ v)) = (panel F L D hd).F (S *ᵥ v) := by
  have h := (covariant_front s e J hc).column u g v
  rw [show b.front J Frame.unit = column F J from funext (Book.front_unit (J := J) he)] at h
  exact h

include hr

theorem panel_row (hL : ∀ g x, L (action J g x) = L x) (n : ℕ) (v : ι → J) :
    S *ᵥ (P *ᵥ (panel F L D hd).row ((panel F L D hd).F (S *ᵥ v)) n) = (panel F L D hd).row ((panel F L D hd).F (S *ᵥ v)) n := by
  let z := (radial J F.ratio^n) ((panel F L D hd).F (S *ᵥ v))
  have hz (g : Group3) : action J g z = z := by
    unfold z
    rw [action_radial,panel_column s e u he hc hd]
  let V : Space J →ₗ[J] J := L.comp (LinearMap.mul J _ z)
  have hV (g : Group3) (y : Space J) : V (action J g y) = V y := by
    change L (z * action J g y) = L (z * y)
    have hh := hL g (z*y)
    rw [map_mul,hz] at hh
    exact hh
  have hq : (panel F L D hd).row ((panel F L D hd).F (S *ᵥ v)) n = V ∘ b.rear J Frame.unit := by
    funext i
    change row F L i z = L (z * b.rear J Frame.unit i)
    rw [mul_comm,Book.rear_unit L he]
  rw [hq]
  exact (covariant_rear s e J hr).row u V hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group
end
