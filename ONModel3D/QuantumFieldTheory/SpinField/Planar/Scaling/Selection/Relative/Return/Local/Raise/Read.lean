module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation
import NonzeroQFT.AngularVolume

/-! A uniform dual translation on every bounded local observation.
The correction belongs to a lower band at the same outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point Config)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (raw unitTest radial packet packet_measurable packet_gram mass)
open Critical.Interaction (radius)
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local move)
open Letter.Packet.Field.Annulus.Symmetry.Physical (avoid)
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Stress.Insertion.Radial (Band state)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ d : ℝ} {r R : Spacing} {u : Point 2} {a : Block}
    (s : Radial.System Q Δ) {b b' : space Q Δ}

private theorem points (ha : Supported r u a) (hu : r.val + radius u ≤ R.val)
    (he : ∀ (x : Config 2 a.n), Function.Injective x →
      (∀ i, ∀ t : ℝ, x i + t • R.val⁻¹ • u ≠ 0) →
      (∀ i, radius (x i) + radius (R.val⁻¹ • u) < 1) →
        ⟪b,state (magneticExtension (normalizedKernel Q)) Δ a.l (x + fun _ => R.val⁻¹ • u)⟫ =
        ⟪b',state (magneticExtension (normalizedKernel Q)) Δ a.l x⟫) :
    ∀ᵐ x : Config 2 a.n, ⟪b',packet (normalizedKernel Q) Δ (a.map (unitTest Δ R 0)) x⟫ =
      ⟪b,packet (normalizedKernel Q) Δ ((a.map (test u)).map (unitTest Δ R 0))
        (x + fun _ => R.val⁻¹ • u)⟫ := by
  let v := R.val⁻¹ • u
  filter_upwards [avoid v a.n,ae_injective_config a.n] with x hx hx'
  let G := magneticExtension (normalizedKernel Q)
  change ⟪b',mass (unitTest Δ R 0 ∘ a.f) x • state G Δ a.l x⟫ =
    ⟪b,mass (unitTest Δ R 0 ∘ (test u ∘ a.f)) (x + fun _ => R.val⁻¹ • u) •
      state G Δ a.l (x + fun _ => R.val⁻¹ • u)⟫
  rw [mass_move,real_inner_smul_right,real_inner_smul_right]
  by_cases hz : mass (unitTest Δ R 0 ∘ a.f) x = 0
  · rw [hz,zero_mul,zero_mul]
  unfold G
  rw [he x hx' hx (margin Δ ha hu hz)]

open Stress.Shear.Net.Packet (gram value)

private theorem move_pair {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F G : Config 2 n → E}
    (hf : StronglyMeasurable F) (hg : StronglyMeasurable G)
    (hi : Integrable (gram F F)) (hj : Integrable (gram G G)) (p : Config 2 n)
    (v w : E) (he : ∀ᵐ x, ⟪v,F x⟫ = ⟪w,G (x+p)⟫) :
    ⟪v,value volume F⟫ = ⟪w,value volume G⟫ := by
  have ht : MeasurePreserving (MeasurableEquiv.addRight p) :=
    measurePreserving_add_right volume p
  exact packet_pair hf hg hi hj _ ht v w he

private theorem paired (ha : Supported r u a) (hu : r.val + radius u ≤ R.val)
    (he : ∀ (x : Config 2 a.n), Function.Injective x →
      (∀ i, ∀ t : ℝ, x i + t • R.val⁻¹ • u ≠ 0) →
      (∀ i, radius (x i) + radius (R.val⁻¹ • u) < 1) →
        ⟪b,state (magneticExtension (normalizedKernel Q)) Δ a.l (x + fun _ => R.val⁻¹ • u)⟫ =
        ⟪b',state (magneticExtension (normalizedKernel Q)) Δ a.l x⟫)
    {L L' : Radial.Ambient Q →L[ℝ] ℝ} (hL : Represents s R b L)
    (hL' : Represents s R b' L') :
    L (shift s u (raw s.regular.products a)) = L' (raw s.regular.products a) := by
  have h₀ := interior Δ ha hu
  have h₁ := interior_move Δ ha hu
  rw [shift_raw,represents_raw s hL _ h₁,represents_raw s hL' _ h₀]
  let v := R.val⁻¹ • u
  let p : Config 2 a.n := fun _ => v
  have hc := s.geometry.conformal
  have hf := packet_measurable hc (a.map (unitTest Δ R 0))
  have hg := packet_measurable hc ((a.map (test u)).map (unitTest Δ R 0))
  have hi := (packet_gram s.regular.products s.moments hc h₀ h₀).1
  have hj := (packet_gram s.regular.products s.moments hc h₁ h₁).1
  exact (move_pair (n := a.n) hf hg hi hj p b' b (points ha hu he)).symm

theorem read_translate (hb : b ∈ Band (magneticExtension (normalizedKernel Q)) Δ d)
    (hu : r.val + radius u ≤ R.val) :
    ∃ b' : space Q Δ, b' - b ∈ Band (magneticExtension (normalizedKernel Q)) Δ (d-1) ∧
      ∀ {H : Field 2 → ℝ} (h : Local r H),
        ⟪b,(h.translate u hu).read s⟫ = ⟪b',(h.enlarge (radius_le hu)).read s⟫ := by
  obtain ⟨b',hb',he⟩ := translate s.geometry.conformal s.geometry.bounded s.finite hb (R.val⁻¹ • u)
  refine ⟨b',hb',?_⟩
  obtain ⟨L,hL⟩ := exists_extension s R b
  obtain ⟨L',hL'⟩ := exists_extension s R b'
  let T := L.comp (shift s u).toContinuousLinearMap - L'
  have hd : Radial.interior Q 0 r ≤ T.ker :=
    dense s u r T fun a ha => sub_eq_zero.mpr (paired s ha hu (he a.l) hL hL')
  intro H h
  have hx : L (shift s u (h.vector s).val) - L' (h.vector s).val = 0 :=
    hd (h.vector s).property
  rw [shift_vector s h (h.translate u hu)] at hx
  unfold Annulus.Local.read
  rw [← hL,← hL']
  exact sub_eq_zero.mp hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
