module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Dual

/-! The unitary transport of a quarter representative determines its magnetic projection. For the complementary algebra it suffices to test the polar images of the real exponential generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Critical Set Metric
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mul conjugate_commutant)
open Scalar (generated generators Test Placement Acts)
open Pose (near)
open Cayley (Far)
open Channel (output)
open Selection.Letter.Packet.Field
open Observer (Normal)
open scoped Topology InnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {c Δ r R D : ℝ} {w : ℂ}
    {j : space Q →ₗᵢ[ℂ] H} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {G : Ground H} {k : Keeps Q Level.Even.Sign.antipode} {U V S : Motion H}
    {B : VonNeumannAlgebra H} {x y z Ω : H}
    {W : Test Q c → ℂ} {F : H → ℝ} {hR : 0 < R} {hD : 0 < D}
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "K₁" => generated (generators j c)
variable (P : Mode.Embedding s e j)
    (g : Placement G j U e k) (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (hn : ∀ a : Test Q c, 1 ≤ ‖a.wave‖) (hK : G.vacuum ∈ generated (generators j c))
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    {i : Cyclic B G.vacuum} {i' : Cyclic B.commutant G.vacuum} {Z : ℕ → Row.self B}
local notation "J₀" => polar (standard u v)


include hg hk hn hK u v in
theorem leg (h : Signal.Represents i i' K₁ F z Z)
    (hv : Acts (generators j c) G.vacuum U V) (hi : conjugate V D₁ = B)
    {a b : Test Q c} (ha : Far a) (hφ : V (j a.wave) = j b.wave) :
    Echo.amplitude j G.vacuum F b = ⟪z,V (P.map (output s false ha))⟫_ℂ := by
  have hp := Pose.transport hv hi i i' (Pose.unit g hg hk u v ha)
  rw [hφ] at hp
  have hl := Echo.normalized hp
  rw [Echo.amplitude,P.sample,mul_assoc,Echo.recover h.reads hK hl.leg hl.first hl.second hl.diagonal,
    inner_smul_right,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ (zero_lt_one.trans_le (hn b)).ne',Complex.ofReal_one,one_mul]

include hg hk hn hK u v in
theorem direct [(generated (generators j c)).HasOrthogonalProjection]
    (h : Signal.Represents i i' K₁ F z Z)
    (hv : Acts (generators j c) G.vacuum U V) (hi : conjugate V D₁ = B)
    (hφ : ∀ b : Test Q c, V (j (near e w hR b).wave) = j b.wave)
    (hW : ∀ b, Echo.amplitude j G.vacuum F b = W b) :
    Normal P W w hR ((K₁).starProjection (V.symm z)) := by
  refine ⟨(K₁).starProjection_apply_mem _,fun a ha => ?_⟩
  rw [Quest.tested (P.mem (Mode.single s ha)),← V.inner_map_map,V.apply_symm_apply,
    ← hW a,leg P g hg hk hn hK u v h hv hi ha (hφ a)]

theorem reflected (h : Signal.Represents i i' K₁ F z Z)
    (hv : V G.vacuum = G.vacuum) (hi : conjugate V D₁ = B.commutant) :
    J₀ (V.symm z) = V.symm z := by
  have hu : Cyclic B.commutant.commutant G.vacuum := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact i
  apply V.injective
  rw [← Pose.polar_move u v i' hu hi hv,V.apply_symm_apply,
    standard_commutant i i' hu,polar_complement,Observer.quarter_fixed h.converges]

include hg hk hn hK in
theorem opposite [(generated (generators j c)).HasOrthogonalProjection]
    (h : Signal.Represents i i' K₁ F z Z)
    (hv : Acts (generators j c) G.vacuum U V) (hi : conjugate V D₁ = B.commutant)
    (hs : Acts (generators j c) G.vacuum U S) (he : conjugate S D₁ = (D₁).commutant)
    (hd : ∀ b : Test Q c, S (j b.wave) = J₀ (j b.wave))
    (hφ : ∀ b : Test Q c, (V*S) (j (near e w hR b).wave) = j (b.circle e w hD).wave)
    (hW : ∀ b, Echo.amplitude j G.vacuum F (b.circle e w hD) = W b)
    (hreal : ∀ b, conj (W b) = W b) :
    Normal P W w hR ((K₁).starProjection (V.symm z)) := by
  have hb : conjugate (V*S) D₁ = B := by
    rw [conjugate_mul,he,← conjugate_commutant,hi,VonNeumannAlgebra.commutant_commutant]
  refine ⟨(K₁).starProjection_apply_mem _,fun a ha => ?_⟩
  have hh := leg P g hg hk hn hK u v h (hv.mul hs) hb ha (hφ a)
  let y := P.map (output s false ha)
  have hm : S y = J₀ y := by
    unfold y
    rw [P.sample]
    have hx := hd ((Pose.turn e ha).circle e Cayley.pole Cayley.positive)
    rw [← Scalar.Test.circle_wave] at hx
    exact hx
  have hr := reflected u v h hv.fixed hi
  have hx : ⟪J₀ (V.symm z),J₀ y⟫_ℂ = ⟪y,V.symm z⟫_ℂ := conjugation_inner _ _ _
  rw [hr,← hm,← V.inner_map_map (V.symm z) (S y),V.apply_symm_apply] at hx
  have hx' : W a = ⟪y,V.symm z⟫_ℂ := ((hW a).symm.trans hh).trans hx
  rw [Quest.tested (P.mem (Mode.single s ha)),← hreal a,hx',inner_conj_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
