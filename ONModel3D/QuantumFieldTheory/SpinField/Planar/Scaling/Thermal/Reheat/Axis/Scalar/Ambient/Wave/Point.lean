module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling.Result

/-! The heat-space stress tensor has exactly the separated magnetic entries with time reflection on both indices. -/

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
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C Ω B J V)

open Root (relative)
open Smear (point_limit window test_mem)
open Surface.Lift (cyclic)

def physical (J : Lp ℂ 2 Q.toMeasure →L[ℂ] E) (p : Scalar.Probe) : E :=
  Smear.point J p.label p.position

theorem separated {x : Point 2} (hx : 0 < x 0) (p : Scalar.Probe) :
    Function.Injective (Fin.cons (timeFlip *ᵥ x) p.position) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,fun _ _ he => p.positive.2 (congrFun he 0)⟩
  rintro ⟨i,hi⟩
  have ht := congrFun hi 0
  simp [timeFlip,Matrix.mulVec_diagonal] at ht
  linarith only [ht,hx,p.positive.1 i]

include A R

theorem block_point {j : ℕ} {x : Point 2} (p : Scalar.Probe) (i t : Fin 3)
    (hx : radius d (j+1) ≤ x 0) {L : ℝ}
    (hL : d.Level S Q 1 one_pos (j+1) p.label (relative p.position (timeFlip *ᵥ x)) i t L) :
    ⟪wave J d (j+1) x i t,physical J p⟫_ℂ =
      ((timeSign i * timeSign t * L : ℝ) : ℂ) := by
  obtain ⟨b,a,z,h⟩ := A.member
  obtain ⟨ρ,hρ,π,G,c⟩ := Surface.exists_realization hS h
  have ht := (Smear.smooth_level c hS h A.growth A.gap A.lower A.upper hL).const_mul
    (timeSign i * timeSign t)
  refine tendsto_nhds_unique (tendsto_const_nhds.inner (point_limit R.toRepresents p.label p.positive))
    (((Complex.continuous_ofReal.tendsto _).comp ht).congr' ?_)
  filter_upwards [Smear.interior p.positive] with m hm
  have htest := test_mem hS hQ p.label hm
  have he := value_inner R (A.future hx i t) (Y := Smear.magnetic Q p.label _) htest
  rw [(A.covariant _).flip,real_inner_smul_left] at he
  exact he.symm

theorem stress_member {x : Point 2} (hx : 0 < x 0) (i t : Fin 3) : stress J d x i t ∈ cyclic C Ω B := by
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (stress_limit A R hx i t) ?_
  filter_upwards [A.room,eventually_small A hx] with j hj hs
  exact Carrier.Total.image R.toRepresents (A.future (hj.1.trans (by linarith only [hs,hx])) i t)

theorem stress_point {x : Point 2} (hx : 0 < x 0) (p : Scalar.Probe) (i t : Fin 3) :
    ⟪stress J d x i t,physical J p⟫_ℂ =
      ((timeSign i * timeSign t * d.limitTensor S Q p.n p.label p.position i t (timeFlip *ᵥ x) : ℝ) : ℂ) := by
  obtain ⟨hx',hy⟩ := Fin.cons_injective_iff.mp (separated hx p)
  let y := relative p.position (timeFlip *ᵥ x)
  have hz : ∀ i, y i ≠ 0 := fun i he => hx' ⟨i,sub_eq_zero.mp he⟩
  have hz' : Function.Injective y := fun i j he => hy (sub_left_injective he)
  obtain ⟨ρ,hap,hρ,hρ'⟩ := ((Design.exists_apart hz hz').and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos))).exists
  let q := timeSign i * timeSign t
  let z j := d.levelValue S Q j p.label y i t
  let w j := ⟪wave J d j x i t,physical J p⟫_ℂ
  have he : ∀ᶠ j in atTop, w j = ((q * z j : ℝ) : ℂ) := by
    filter_upwards [d.size_eventually (r := 1) hρ, A.room, eventually_small A hx,
      eventually_gt_atTop 0] with j h₁ h₂ h₃ hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hm := d.levelValue_spec (d.level_exists hS A.growth A.gap A.lower A.upper one_pos
      hρ hρ'.le h₁ Q p.label hap i t)
    exact block_point A R p i t (h₂.1.trans (by linarith only [h₃,hx])) hm
  have ht : Tendsto w atTop (𝓝 ⟪stress J d x i t,physical J p⟫_ℂ) :=
    (stress_limit A R hx i t).inner tendsto_const_nhds
  have hq : q * q = 1 := by simp only [q,timeSign]; split_ifs <;> norm_num
  have hl : Tendsto z atTop (𝓝 (limUnder atTop z)) := by
    refine tendsto_nhds_limUnder ⟨_,(((Complex.continuous_re.tendsto _).comp ht).const_mul q).congr' ?_⟩
    filter_upwards [he] with j hj
    simp only [Function.comp_apply,hj,Complex.ofReal_re,← mul_assoc,hq,one_mul]
  exact tendsto_nhds_unique ht (((Complex.continuous_ofReal.tendsto _).comp
    (hl.const_mul q)).congr' (he.mono fun _ h => h.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
