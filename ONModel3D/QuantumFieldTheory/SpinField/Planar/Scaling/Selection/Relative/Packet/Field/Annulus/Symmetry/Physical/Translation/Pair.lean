module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation.Change
import NonzeroQFT.AngularVolume

/-! Joint truncation passes the pointwise identity along
a translation path to the radial pairings of overlapping windows.
No absolute Bochner bound on the full vector packet is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom raw unitTest unit_apply unit_interior unplace placed radial)
open Stress.Shear.Net.Law (localSpace_eq_punctured product_ae)
open Critical.Interaction (radius)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {r R : Spacing} {u : Point 2} {a : Block}
    (s : Field.Radial.System Q Δ)

open Stress.Shear.Net.Window (packet packet_measurable packet_gram mass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Stress.Insertion.Radial (Lowest state)
variable {b : space Q Δ}

include s in
theorem point_pair (hb : Lowest b) (ha : Supported r u a) (hu : r.val + radius u ≤ R.val) :
    ∀ᵐ x : Config 2 a.n, ⟪b,packet (normalizedKernel Q) Δ (a.map (unitTest Δ R 0)) x⟫ =
      ⟪b,packet (normalizedKernel Q) Δ ((a.map (test u)).map (unitTest Δ R 0))
        (x + fun _ => R.val⁻¹ • u)⟫ := by
  let v := R.val⁻¹ • u
  have hc := s.geometry.conformal
  filter_upwards [avoid v a.n,ae_injective_config a.n] with x hx he
  let G := magneticExtension (normalizedKernel Q)
  change ⟪b,mass (unitTest Δ R 0 ∘ a.f) x • state G Δ a.l x⟫ =
    ⟪b,mass (unitTest Δ R 0 ∘ (test u ∘ a.f)) (x + fun _ => R.val⁻¹ • u) •
      state G Δ a.l (x + fun _ => v)⟫
  rw [mass_move]
  by_cases hz : mass (unitTest Δ R 0 ∘ a.f) x = 0
  · rw [hz,zero_smul,zero_smul]
  rw [real_inner_smul_right,real_inner_smul_right,
    constant hc hb a.l he hx (margin Δ ha hu hz)]

include s in
theorem radial_pair (hb : Lowest b) (ha : Supported r u a) (hu : r.val + radius u ≤ R.val) :
    ⟪b,radial (normalizedKernel Q) Δ (a.map (unitTest Δ R 0))⟫ =
      ⟪b,radial (normalizedKernel Q) Δ ((a.map (test u)).map (unitTest Δ R 0))⟫ := by
  let a₀ := a.map (unitTest Δ R 0)
  let a₁ := (a.map (test u)).map (unitTest Δ R 0)
  have hi := interior Δ ha hu
  have hj := interior_move Δ ha hu
  let p : Config 2 a.n := fun _ => R.val⁻¹ • u
  have hc := s.geometry.conformal
  have hf := packet_measurable hc a₀
  have hg := packet_measurable hc a₁
  have hf' := (packet_gram s.regular.products s.moments hc hi hi).1
  have hg' := (packet_gram s.regular.products s.moments hc hj hj).1
  exact change_variables (n := a.n) hf hg hf' hg' p b (point_pair s hb ha hu)

theorem test_pair {L : Field.Radial.Ambient Q →L[ℝ] ℝ} (hL : Represents s R b L)
    (hb : Lowest b) (ha : Supported r u a) (hu : r.val + radius u ≤ R.val) :
    L (shift s u (raw s.regular.products a)) = L (raw s.regular.products a) := by
  rw [shift_raw,represents_raw s hL _ (interior_move Δ ha hu),
    represents_raw s hL _ (interior Δ ha hu),radial_pair s hb ha hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Translation
end
