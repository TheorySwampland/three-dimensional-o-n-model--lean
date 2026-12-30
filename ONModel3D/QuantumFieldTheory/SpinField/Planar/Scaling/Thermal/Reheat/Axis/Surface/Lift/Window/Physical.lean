module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Window.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Gap.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate
import Mathlib.MeasureTheory.Group.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier.Total.Range
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Ordered.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Clock.Physical

/-! The complete magnetic image is the heat-generated sector, with the same time and wedge-normal translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

section

open Critical Critical.Interaction Filter MeasureTheory
open Critical.Vacuum (moment moment_make make)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (average average_self)
open scoped InnerProductSpace Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}
open Equator.Rigid.Special.Axis.Probe (Letter Slice level_pos level_top)

open Equator.Rigid.Special.Axis.Probe (chain realConjugate)
open Equator.Rigid.Special.Axis.MagneticNet (chainTime shiftSlice ray_chain_real ray_chain_inner_zero)
open Equator.Rigid.Special.Axis.Margin (slabTime)

section Slice
variable {hm : RepresentsMoments Q M} {T : Probe.Traces hm} (h : Wick T C Ω B)

theorem shiftSlice_pulse (s : ℝ) (w : Slice) {c : ℝ} (hc : 0 < c) :
    h.pulseWindow (shiftSlice s w) hc = realConjugate C s (h.pulseWindow w hc) := by
  simp only [Wick.pulseWindow, ← h.clock.average_translate]
  apply ContinuousLinearMap.ext
  intro x
  simp only [Probe.average_apply]
  let F := B (cut w.b hc)
  refine (integral_add_right_eq_self (fun t : ℝ =>
    w.temporal (t-s) • (C (t : ℂ) * F * C (-(t : ℂ))) x) s).symm.trans ?_
  refine integral_congr_ae (.of_forall fun t => ?_)
  change w.temporal (t+s-s) • (C ((t+s : ℝ) : ℂ) * F * C (-((t+s : ℝ) : ℂ))) x =
    w.temporal t • (C (t : ℂ) * (C (s : ℂ) * F * C (-(s : ℂ))) * C (-(t : ℂ))) x
  have h₁ : C ((t+s : ℝ) : ℂ) = C (t : ℂ) * C (s : ℂ) := by
    rw [Complex.ofReal_add, h.clock.add (by simp) (by simp)]
  have h₂ : C (-((t+s : ℝ) : ℂ)) = C (-(s : ℂ)) * C (-(t : ℂ)) := by
    rw [Complex.ofReal_add, neg_add_rev, h.clock.add (by simp) (by simp)]
  simp only [add_sub_cancel_right, h₁, h₂, mul_assoc]

theorem ray_slice_real {k : ℕ} (w : Fin k → Slice) (d : Fin k → ℝ) (n : ℕ) (s : ℝ) :
    chain C Ω k (fun i => (s : ℂ) * (d i : ℂ)) (fun i => h.pulseWindow (w i) (level_pos n)) =
      h.productWindow n (List.ofFn fun i => shiftSlice (chainTime s d i) (w i)) Ω := by
  rw [ray_chain_real h.clock, Wick.productWindow, List.map_ofFn]
  simp only [Function.comp_def, shiftSlice_pulse h]

theorem ray_slice_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} (I : E →ₗᵢ[ℂ] H)
    (hI : ∀ w : List Slice, Tendsto (fun n => h.productWindow n w Ω) atTop
      (𝓝 (I (A.vector (w.map Slice.entry)))))
    {k : ℕ} (w : Fin k → Slice) (d : Fin k → ℝ) (s : ℝ) :
    ∃ x : E, Tendsto (fun n =>
      chain C Ω k (fun i => (s : ℂ) * (d i : ℂ))
        (fun i => h.pulseWindow (w i) (level_pos n))) atTop (𝓝 (I x)) := by
  let w' := List.ofFn fun i => shiftSlice (chainTime s d i) (w i)
  exact ⟨A.vector (w'.map Slice.entry),
    (hI w').congr fun n => (ray_slice_real h w d n s).symm⟩

end Slice

variable {S : LatticeFamily} {η c R : ℝ}
    (hS : IsRawField S) (hg : Growth η c R) (hη : 0 < η) (hc : 0 < c)
    (hR : 0 < R) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (hM : Reconstructs Q M W) {T : Probe.Traces hM.1}
    (h : Wick T C Ω B) (hd : cyclic C Ω B = ⊤)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W)

section
variable (I : E →ₗᵢ[ℂ] H)
    (hI : ∀ w : List Letter, Tendsto (fun n => h.product n w Ω) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))
    (u : H) (hU : ∀ x, ⟪u,I x⟫_ℂ = 0)

include hS hg hη hc hR hQ hline h hd hr had hw hW hI hU

theorem euclidean {k : ℕ} (w : Fin k → Slice) (d : Fin k → ℝ) (hpos : ∀ i, 0 < d i) :
    Tendsto (fun n => ⟪u, chain C Ω k (fun i => Complex.I * (d i : ℂ))
      (fun i => h.pulseWindow (w i) (level_pos n))⟫_ℂ) atTop (𝓝 0) := by
  have hwin := strong_window_limit hS hg hη hc hR hQ hline hM h hd hr had hw hW I hI
  obtain ⟨D,hD⟩ := Wick.controlled hS hg hη hc hR hQ hline h hd (fun i => (w i).b)
    (z := fun n _ => (n:ℝ)+1) (fun n _ => level_pos n)
  have hh := h.clock.real_average_word_norm_bound hD (χ := fun i => (w i).temporal)
    (fun i => (w i).smooth) (fun i => (w i).compact) (fun n i => h.self _)
  obtain ⟨R,hR⟩ := hh
  refine ray_chain_inner_zero h.clock _ d hpos (R := R) hR u ?_
  intro s
  obtain ⟨x,hx⟩ := ray_slice_limit h I hwin w d s
  have hh' := ((innerSL ℂ u).continuous.tendsto (I x)).comp hx
  simpa only [Function.comp_def, innerSL_apply_apply, hU, Wick.pulseWindow] using hh'

theorem bare_word (k : ℕ) (b : Fin k → Letter) (d : Fin k → ℝ) (hpos : ∀ i, 0 < d i) :
    Tendsto (fun n => ⟪u,chain C Ω k (fun i => Complex.I * (d i : ℂ))
      (fun i => B (cut (b i) (level_pos n)))⟫_ℂ) atTop (𝓝 0) := by
  apply h.clock.remove_average (z := fun i => Complex.I * (d i : ℂ))
    (B := fun n i => B (cut (b i) (level_pos n))) (fun i => by simpa using hpos i)
    (fun i _ hs => Gap.limit hS hQ T (b i) hg hη hc hR hline h hd hs)
  intro m
  let w (i : Fin k) : Slice :=
    ⟨b i, slabTime m, Probe.slab_smooth_time m, Probe.slab_compact_time m⟩
  exact euclidean hS hg hη hc hR hQ hline hM h hd hr had hw hW I hI u hU w d hpos

end

open Recovery.Plane (futureSpace)
open Scalar.Ambient.Carrier (represents word)
open Scalar.Ambient.Carrier.Total (projected_zero range_eq)

include hS hg hη hc hR hQ hline h hd hr had hw hW

theorem surjective (I : E →ₗᵢ[ℂ] H)
    (hI : ∀ w : List Letter, Tendsto (fun n => h.product n w Ω) atTop
      (𝓝 (I (A.vector (w.map Letter.entry))))) :
    Function.Surjective I := by
  let L := LinearMap.range I.toLinearMap
  have hL : IsClosed (L : Set H) :=
    I.isometry.antilipschitzWith.isClosed_range I.isometry.uniformContinuous
  let : CompleteSpace L := hL.completeSpace_coe
  have heq : L = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    refine eq_bot_iff.mpr fun u hu => ?_
    rw [Submodule.mem_bot]
    have ho : ∀ x, ⟪u,I x⟫_ℂ = 0 :=
      fun x => (L.mem_orthogonal' u).mp hu _ ⟨x,rfl⟩
    obtain ⟨J,r⟩ := represents hS hQ h
    have hp : J.adjoint u ∈ (futureSpace Q)ᗮ := by
      refine projected_zero (hS := hS) (hQ := hQ) (T := T) ?_
      intro k b d hd'
      refine (bare_word hS hg hη hc hR hQ hline hM h hd hr had hw hW I hI u ho k b d hd').congr
        fun n => ?_
      let U (i : Fin k) := cut (b i) (level_pos n)
      have hm : Positive (List.ofFn fun i => (d i,U i)) := by
        intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        exact hd' i
      rw [ContinuousLinearMap.adjoint_inner_left,r.exact_word hm]
      exact congrArg (fun v => ⟪u,v⟫_ℂ)
        (chain_eq C Ω B (fun i => Complex.I * (d i:ℂ)) d U (fun i => mul_comm _ _))
    have hc' : IsClosed {z : H | ⟪u,z⟫_ℂ = 0} :=
      isClosed_eq (innerSL ℂ u).continuous continuous_const
    have hz : closure (J '' (futureSpace Q : Set (Lp ℂ 2 Q.toMeasure))) ⊆
        {z : H | ⟪u,z⟫_ℂ = 0} := by
      refine closure_minimal ?_ hc'
      rintro _ ⟨v,hv,rfl⟩
      change ⟪u,J v⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact Submodule.inner_left_of_mem_orthogonal hv hp
    rw [range_eq r,hd] at hz
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (hz (show u ∈ (⊤ : Submodule ℂ H) from Submodule.mem_top))
  intro v
  change v ∈ L
  rw [heq]
  exact Submodule.mem_top

end

section

open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (Letter)
open Equator.Projection.Gevrey (windows)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}
variable {S : LatticeFamily} {η c R : ℝ}
    (hS : IsRawField S) (hg : Growth η c R) (hη : 0 < η) (hc : 0 < c)
    (hR : 0 < R) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (hM : Reconstructs Q M W) {T : Probe.Traces hM.1}
    (h : Wick T C Ω B)
variable {G : Ground H} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : JointField 2 E (Fin 2)}

include hS hg hη hc hR hQ hline h
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation)

theorem physical (a : Location G C B) (hΩ : G.vacuum = Ω)
    (D : Equator.Projection.Entire.System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W)
    (U : Translation H) (hT : U.Covariant G.net.alg) (hv : ∀ p, U.op p G.vacuum = G.vacuum)
    (hs : MagneticNet.Null.Spectrum U) (ht : ∀ s : ℝ, U.op (ofSpaceTime s 0 0) = C s) :
    ∃ I : E →ₗᵢ[ℂ] cyclic C Ω B,
      let Tm := Transfer.translation D.regular D.adjoint hw hM.2.2.2.1
      MagneticNet.LocalEmbedding
        (MagneticNet.ground D hl hw hM.2.2.2.1) G ((cyclic C Ω B).subtypeₗᵢ.comp I) ∧
      Set.range ((cyclic C Ω B).subtypeₗᵢ.comp I) = (cyclic C Ω B : Set H) ∧
      (∀ s x, (I (Tm.op (ofSpaceTime s 0 0) x)).val = U.op (ofSpaceTime s 0 0) (I x).val) ∧
      ∀ s x, (I (Tm.op (s,0,s) x)).val = U.op (s,0,s) (I x).val := by
  obtain ⟨I,hI,hlim,htime,hnorm⟩ := on_physical hS hg hη hc hR hQ hline hM h
    a hΩ D hl hw U hT hv hs ht
  have hi : Function.Surjective I :=
    surjective hS hg hη hc hR hQ hline hM h.restrict h.total D.regular D.adjoint hw
      hM.2.2.2.1 I hlim
  refine ⟨I,hI,?_,htime,hnorm⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (I x).property
  · intro hy
    obtain ⟨x,hx⟩ := hi ⟨y,hy⟩
    exact ⟨x,congrArg Subtype.val hx⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
