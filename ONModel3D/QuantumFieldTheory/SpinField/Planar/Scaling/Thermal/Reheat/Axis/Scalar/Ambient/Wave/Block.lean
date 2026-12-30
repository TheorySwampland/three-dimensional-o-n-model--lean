module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Series.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range

/-! Construct the physical tensor approximants and their exact heat and spatial translation identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave

open Critical Filter MeasureTheory QFTInfra.Foundation
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le fraction_succ fraction_bound)
open Entry (block scale count_one)
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Divergence.Field
  (Covariant point spatial point_move future_of_local complexify_inner complexify_mirror timeFlip
    timeFlip_point timeSign)
open Equator.Rigid.Special.Axis.Divergence.Slice (complexify complexify_ae complexify_norm)
open Equator.Rigid.Special.Axis.Divergence.Local (cool cool_bound)
open Equator.Rigid.Special.Axis.Divergence.Radial (Plane Shifts)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Carrier (Realizes mirror_preserving)
open Surface.Lift (Cut)
open scoped Topology InnerProductSpace Matrix

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design}

/-- A single price schedule for all heights and tensor components. -/
structure Cost (S : LatticeFamily) (Q : FieldLaw 2) (d : Design) where
  η : ℝ
  c : ℝ
  U : ℝ
  growth : Growth η c U
  gap : 0 < η
  lower : 0 < c
  upper : 0 < U
  raw : IsRawField S
  member : Q ∈ family S
  δ : ℝ
  B : ℝ
  rate : 0 < δ
  small : δ < 1
  size : 1 ≤ B
  estimate : ∀ᶠ j in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → 8 * fraction j ^ (δ/4) ≤ ρ →
    ∀ i t, |⟪Series.diff d Q j 0 i t,Series.diff d Q j (Pi.single 0 (2*ρ)) i t⟫_ℝ| ≤
      Series.price B δ ρ j ^ 2

theorem cost {η c U : ℝ} {K : Set (FieldLaw 2)} {H : ℝ}
    (hS : IsRawField S) (hg : Growth η c U) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < U) (hQ : Q ∈ family S) (hK : Q ∈ K)
    (hs : d.Settled S K H 0 1) (hH : 0 ≤ H) : Nonempty (Cost S Q d) := by
  obtain ⟨δ,B,hδ,hδ',hB,hw⟩ := Series.settled_series hs hH
  exact ⟨⟨η,c,U,hg,hη,hc,hC,hS,hQ,δ,B,hδ,hδ',hB,
    Series.continuum hS hg hη hc hC hQ hK hB hw⟩⟩

def radius (d : Design) (j : ℕ) := 203 * fraction j * d.trim j

namespace Cost

variable (A : Cost S Q d)

theorem room :
    ∀ᶠ j in atTop, radius d j ≤ fraction j ^ (A.δ/4) ∧ radius d (j+1) ≤ fraction j ^ (A.δ/4) := by
  have ht := fraction_bound.tendsto_zero.rpow_const
    (Or.inr (by norm_num : (0:ℝ) ≤ (1/2:ℝ)/2))
  rw [Real.zero_rpow (by norm_num : (1/2:ℝ)/2 ≠ 0)] at ht
  have hs : ∀ᶠ j in atTop, radius d j ≤ fraction j ^ (A.δ/4) := by
    filter_upwards [fraction_bound.absorb (by norm_num : (0:ℝ) < 1/2) d.A,
      ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/203)] with j hj hm
    have hf := fraction_pos j
    change (fraction j)^(1/2:ℝ) * d.trim j ≤ _ at hj
    have hh := hj.trans_lt hm
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hf (fraction_le j)
      (show A.δ/4 ≤ (1/2:ℝ) by linarith only [A.small]))
    rw [← mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hf (1/2:ℝ)),← Real.rpow_add hf,
      show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
    calc
      _ = fraction j * (203 * (fraction j^(1/2:ℝ) * d.trim j)) := by unfold radius; ring
      _ ≤ fraction j := mul_le_of_le_one_right hf.le (by linarith only [hh])
  have hu : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [hs,hu.eventually hs] with j h₁ h₂
  refine ⟨h₁,h₂.trans (Real.rpow_le_rpow (fraction_pos _).le ?_ (by linarith only [A.rate]))⟩
  rw [fraction_succ]
  exact half_le_self (fraction_pos j).le

include A

theorem covariant (j : ℕ) : Covariant Q (block d Q j) :=
  Entry.block_covariant A.raw A.growth A.gap A.lower A.upper d A.member j

theorem future {j : ℕ} {x : Point 2} (hx : radius d j ≤ x 0) (i t : Fin 3) :
    complexify Q (block d Q j x i t) ∈ Recovery.Plane.futureSpace Q :=
  future_of_local hx (Entry.entry_local A.raw A.growth A.gap A.lower A.upper A.member d.window
    (Grid.heights d.k d.height) d.k (count_one d) (d.trim_one j) (scale j) x i t).1

theorem trace (j : ℕ) (x : Point 2) : ∑ i, block d Q j x i i = 0 :=
  Entry.entry_trace A.raw A.growth A.gap A.lower A.upper A.member d.window
    (Grid.heights d.k d.height) d.k (count_one d) (d.trim_one j) (scale j) x

end Cost

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {T : Probe.Traces hm}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {B : Cut → E →L[ℂ] E} {Ω : E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C Ω B J V)

def value (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (X : Space Q) := J (complexify Q X)

def wave (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (d : Design) (j : ℕ) (x : Point 2) (i t : Fin 3) :=
  value J (block d Q j x i t)

include R

theorem value_inner {X Y : Space Q} (hX : complexify Q X ∈ Recovery.Plane.futureSpace Q)
    (hY : complexify Q Y ∈ Recovery.Plane.futureSpace Q) :
    ⟪value J X,value J Y⟫_ℂ =
      ((⟪Lp.compMeasurePreservingₗᵢ ℝ zeroMirror (mirror_preserving hS hQ) X,Y⟫_ℝ : ℝ) : ℂ) := by
  rw [← complexify_inner,← complexify_mirror]
  exact R.toRepresents.gram (Carrier.Total.contains_future hS hQ T hX)
    (Carrier.Total.contains_future hS hQ T hY)

theorem value_sq {X : Space Q} (hX : complexify Q X ∈ Recovery.Plane.futureSpace Q) :
    ‖value J X‖^2 = ⟪Lp.compMeasurePreservingₗᵢ ℝ zeroMirror (mirror_preserving hS hQ) X,X⟫_ℝ := by
  have h := value_inner R hX hX
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)

theorem value_norm (X : Space Q) : ‖value J X‖ ≤ ‖X‖ := by
  rw [← complexify_norm X]
  simpa only [value,one_mul] using J.le_of_opNorm_le R.norm (complexify Q X)

include A

theorem moves {j : ℕ} {x : Point 2} {s : ℝ} (hx : radius d j ≤ x 0) (hs : 0 ≤ s)
    (y : Plane) (i t : Fin 3) :
    wave J d j (spatial y + (Pi.single 0 s + x)) i t =
      V y (cool C s (wave J d j x i t)) := by
  let z := Pi.single 0 s + x
  have hz : radius d j ≤ z 0 := by
    simp only [z,Pi.add_apply,Pi.single_eq_same]
    exact hx.trans (le_add_of_nonneg_left hs)
  have hy : radius d j ≤ (spatial y + z) 0 := by simpa [spatial] using hz
  have hmem (p : Point 2) (hp : radius d j ≤ p 0) :=
    Carrier.Total.contains_future hS hQ T (A.future hp i t)
  have ht : wave J d j z i t = cool C s (wave J d j x i t) := by
    unfold wave value z
    rw [← (A.covariant j).move,← complexify_mirror]
    exact R.toRepresents.forward_map hs (hmem x hx)
  rw [← ht]
  change value J (block d Q j (spatial y+z) i t) = V y (value J (block d Q j z i t))
  have hmove := congrArg (complexify Q) ((A.covariant j).move (spatial y) z i t)
  rw [← complexify_mirror] at hmove
  unfold value
  rw [← hmove]
  exact R.space y (hmem z hz) (hmove.symm ▸ hmem _ hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
