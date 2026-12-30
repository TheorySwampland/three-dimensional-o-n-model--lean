module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Vanish
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Phase.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Decay

/-! Lift each dyadic thermal stress component into the real local hull at vanishing height. -/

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

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {T : Probe.Traces hm}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {B : Cut → E →L[ℂ] E} {Ω : E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Critical.Rotation.Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C Ω B J V)

open Equator.Loop.Time.Light.Plane (rectangle)
open Equator.Rigid.Special.Axis.Divergence.Field
  (weight excess weight_power excess_vanish weight_nonneg spot_axis point_axis)
open Equator.Rigid.Special.Axis.Divergence.Local
  (products Dominated spread times Gevrey order placed lifted_vanish)
open Equator.Rigid.Special.Axis.Divergence.Radial (translate raised translate_moves)
open Equator.Rigid.Special.Axis.Turn (Event)
open Stress.Fixed
open scoped Topology ContDiff ComplexConjugate

def sheet (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (d : Design) (i j : Fin 3) (q : ℝ × Critical.Rotation.Plane) :=
  stress J d (point q) (Equiv.swap 1 2 i) (Equiv.swap 1 2 j)

private theorem parity (i j : Fin 3) : ((timeSign (Equiv.swap 1 2 i) * timeSign (Equiv.swap 1 2 j) : ℝ) : ℂ) =
    if (i = 0 ↔ j = 0) then 1 else -1 := by
  have h (i : Fin 3) : timeSign (Equiv.swap 1 2 i) = if i = 0 then -1 else 1 := by
    have : Equiv.swap (1 : Fin 3) 2 i = 0 ↔ i = 0 := by revert i; decide
    simp only [timeSign,this]
  rw [h,h]
  by_cases h₁ : i = 0 <;> by_cases h₂ : j = 0 <;> simp [h₁,h₂]

include A R

set_option maxHeartbeats 900000 in
theorem component_vanish {N : VonNeumannAlgebra E} {e f : ℂ}
    (hN : ∀ k : Cut, k.d = e → k.e = f → B k ∈ N) {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ y : Critical.Rotation.Plane, ‖y‖ < δ → Slice.chart y ∈ rectangle e f)
    {ψ : Event → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hg : Gevrey (fun j => ∫ q, |times ψ j q|) A₀) {h₀ : ℝ} (hτ : 0 < h₀) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (Φ : E →L[ℝ] F) (hΦ : ∀ x, ‖Φ x‖ ≤ ‖x‖)
    (hz : ∀ (m : ℕ) (L : Fin m → E →L[ℂ] E) (u : Fin m → ℝ) (c : ℂ),
      (∀ i, L i ∈ N) → (∀ i, |u i| ≤ h₀) →
      Φ (spread (translate C V) ψ ((c • placed C L u) Ω + star (c • placed C L u) Ω)) = 0)
    (i j : Fin 3) :
    Tendsto (fun n => Φ (raised C V ψ Local.order (rise A n)
      (Radial.real (sheet J d) i j (rise A n,0)))) atTop (𝓝 0) := by
  have hC := R.wick.clock
  have hR := R.shifts
  let i' := Equiv.swap 1 2 i
  let j' := Equiv.swap 1 2 j
  let c : ℂ := if (i = 0 ↔ j = 0) then 1 else -Complex.I
  let s : ℂ := ((timeSign i' * timeSign j' : ℝ) : ℂ)
  have hcs : conj c * s = c := by
    simp only [s,i',j',parity,c]
    split_ifs <;> simp
  have hc₁ : ‖c‖ = 1 := by
    simp only [c]
    split_ifs <;> simp
  have hc₂ : ‖conj c‖ = 1 := by rw [RCLike.norm_conj,hc₁]
  let X (n : ℕ) := complexify Q (block d Q n (Pi.single 0 (rise A n)) i' j')
  let P (n : ℕ) := Carrier.Phase.pair hS hQ J (rise A n) (X n)
  let v (n : ℕ) := wave J d n (Pi.single 0 (rise A n)) i' j'
  let w (n : ℕ) := stress J d (Pi.single 0 (rise A n)) i' j'
  have hreal (n) : Radial.real (sheet J d) i j (rise A n,0) = c • w n := by
    simp only [Radial.real,sheet,point_axis,c,w,i',j']
    split_ifs
    · rw [one_smul]
    · rfl
  simp only [hreal]
  have hval : Tendsto (fun n => (scale n).val) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_bound.tendsto_zero,.of_forall fraction_pos⟩
  refine lifted_vanish (l := atTop) (S := fun j => spread (translate C V) (times ψ j))
    (K := fun n => Equator.Rigid.Special.Axis.Divergence.Field.weight d.window d.k (d.trim n) (fraction n)⁻¹ (scale n))
    (r := fun n => Equator.Rigid.Special.Axis.Divergence.Field.excess d.window d.k (d.trim n) (fraction n)⁻¹ (scale n) + fraction n)
    (x := fun n => (c • (P n).1,conj c • (P n).2)) (T := N) (q := price A)
    ((translate_moves hC hR).smear hψ hc) hC hA₀ hg hτ (rise_limit A) Φ hΦ hz ?_ ?_
    (weight_power (count_one d) d.hA (div_pos A.rate (by norm_num : (0:ℝ) < 32)) hval) ?_ (price_limit A) ?_
  · have ht := ((rise_limit A).mono_right nhdsWithin_le_nhds).eventually_le_const (half_pos hδ)
    filter_upwards [radius_rise A,ht] with n h₁ h₂
    have hx₀ : (Pi.single 0 (rise A n) : Point 2) 0 = rise A n := Pi.single_eq_same _ _
    obtain ⟨y,hy,hd⟩ := Carrier.Phase.near_hull R.toRepresents A.growth A.gap A.lower A.upper hN
      d.window (Grid.heights d.k d.height) d.k (count_one d) (d.trim_one n) (scale n)
      (Pi.single 0 (rise A n)) i' j' (h₁.trans_eq hx₀.symm) (half_pos hδ) (fun y hy => by
        rw [spot_axis,sub_zero] at hy
        exact hin y (lt_of_lt_of_le hy ((add_le_add_left (h₁.trans h₂) _).trans_eq (add_halves δ))))
      ((one_le_inv₀ (fraction_pos n)).mpr (fraction_le n)) (fraction_pos n)
    rw [hx₀] at hy hd
    refine ⟨(c • y.1,conj c • y.2),?_,?_⟩
    · exact hy.turn fun v hv => Local.products_turn hC N.one_mem (fun c B hB => N.smul_mem hB c) (rise_pos A n) hc₁.le hv
    · refine le_trans (max_le ?_ ?_) hd
      · change ‖c • (P n).1 - c • y.1‖ ≤ _
        rw [← smul_sub,norm_smul,hc₁,one_mul]
        exact norm_fst_le (P n - y)
      · change ‖conj c • (P n).2 - conj c • y.2‖ ≤ _
        rw [← smul_sub,norm_smul,hc₂,one_mul]
        exact norm_snd_le (P n - y)
  · exact .of_forall fun n => weight_nonneg (d.trim_one n)
      ((one_le_inv₀ (fraction_pos n)).mpr (fraction_le n)) (scale n)
  · have hx := (excess_vanish (W := d.window) (count_one d)
      d.hA hval).add fraction_bound.tendsto_zero
    rw [add_zero] at hx
    exact hx
  · filter_upwards [cost_limit A R] with n hn
    have h₅ := hn i' j'
    have hP₁ : (P n).1 = v n := rfl
    have hP₂ : (P n).2 = s • v n := by
      have h₆ := Carrier.Phase.flip_covariant hS hQ (A.covariant n)
        (Pi.single 0 (rise A n)) (by rw [Pi.single_eq_same]) i' j'
      rw [Pi.single_eq_same] at h₆
      change J (Carrier.Phase.flip hS hQ (rise A n) (X n)) = _
      rw [h₆,map_smul]
      rfl
    rw [hP₁,hP₂,smul_smul,hcs,← smul_sub,norm_smul,hc₁,one_mul]
    exact ⟨h₅,h₅⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
