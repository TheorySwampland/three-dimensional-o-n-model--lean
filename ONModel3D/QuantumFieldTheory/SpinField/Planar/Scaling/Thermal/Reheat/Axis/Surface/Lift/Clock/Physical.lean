module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Sector
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Normal

/-! Intertwine the magnetic thermal embedding with real time and wedge-normal translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

section

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}
open Critical.Interaction Filter QFTInfra.WightmanAxiom
open Equator.Rigid.Special.Axis.Probe (Letter average_apply average_integrable level_pos)
open Equator.Rigid.Special.Axis.MagneticNet (timeLetter timeLetter_temporal timeWord_entries)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation)
open scoped Topology

variable {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S) (h : Wick T C Ω B)

include hS hQ h

private theorem same_clock_heat (s : ℝ) (a : Letter) {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : 0 < t) {l : Steps} (hl : Positive l) :
    act C B ((t,cut (timeLetter s a) hc)::l) Ω = act C B ((t,cut a hc)::l) Ω := by
  let b := cut (timeLetter s a) hc
  let b' := cut a hc
  have hp : Positive ((t,b)::l) := positive_cons.mpr ⟨ht,hl⟩
  have hp' : Positive ((t,b')::l) := positive_cons.mpr ⟨ht,hl⟩
  have he (r : Steps) (hr : Positive r) :
      ⟪act C B r Ω,act C B ((t,b)::l) Ω⟫_ℂ =
        ⟪act C B r Ω,act C B ((t,b')::l) Ω⟫_ℂ := by
    rw [Wick.pair hS hQ h hr (present h.clock T B hp),
      Wick.pair hS hQ h hr (present h.clock T B hp')]
    rfl
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he _ hp,he _ hp',sub_self,sub_self,sub_self]

private theorem sharp_time (s : ℝ) (a : Letter) {c : ℝ} (hc : 0 < c) :
    sharp C Ω B (cut (timeLetter s a) hc) = sharp C Ω B (cut a hc) := by
  let b := cut (timeLetter s a) hc
  let b' := cut a hc
  let F := B b - B b'
  have hspan : Submodule.span ℂ (seeds C Ω B) ≤ LinearMap.ker F.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l,hl,rfl⟩
    have hzero (t : ℝ) (hs : 0 < t) :
        C ((t:ℂ)*Complex.I) (F (act C B l Ω)) ∈ (⊥ : Submodule ℂ H) := by
      unfold F
      rw [Submodule.mem_bot,_root_.sub_apply,map_sub,sub_eq_zero]
      exact same_clock_heat hS hQ h s a hc hs hl
    have hz : IsClosed ((⊥ : Submodule ℂ H) : Set H) := by
      change IsClosed ({0} : Set H)
      exact isClosed_singleton
    have hx := orbit_mem h.clock _ hz _ hzero (show 0 ≤ (0:ℂ).im by simp)
    rw [h.clock.zero,one_apply_eq_self,Submodule.mem_bot] at hx
    exact hx
  have hker := Submodule.topologicalClosure_minimal _ hspan F.isClosed_ker
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [h.sharp_val,h.sharp_val]
  exact sub_eq_zero.mp (hker x.property)

local notation "K" => cyclic C Ω B
local notation "τ" => time C Ω B
local notation "Ψ" => origin C Ω B

private theorem time_pulse (s : ℝ) (b : Letter) {c : ℝ} (hc : 0 < c) (x : K) :
    h.restrict.pulse (timeLetter s b) hc (τ s x) = τ s (h.restrict.pulse b hc x) := by
  let F := sharp C Ω B (cut b hc)
  have hB : sharp C Ω B (cut (timeLetter s b) hc) = F := sharp_time hS hQ h s b hc
  simp only [Wick.pulse, average_apply, hB, timeLetter_temporal]
  have hmap := ((τ (s : ℂ)).restrictScalars ℝ).integral_comp_comm
    (average_integrable h.clock_restrict b.temporal_smooth.continuous b.temporal_compact (sharp C Ω B (cut b hc)) x)
  change (∫ u : ℝ, τ s (b.temporal u • (τ (u : ℂ) * sharp C Ω B (cut b hc) * τ (-(u : ℂ))) x)) =
    τ s (∫ u : ℝ, b.temporal u • (τ (u : ℂ) * sharp C Ω B (cut b hc) * τ (-(u : ℂ))) x) at hmap
  refine Eq.trans ?_ hmap
  refine (integral_add_right_eq_self (fun u : ℝ =>
    b.temporal (u - s) • (τ (u : ℂ) * F * τ (-(u : ℂ))) (τ s x)) s).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with u
  have hpre : τ ((u + s : ℝ) : ℂ) = τ s * τ u := by
    rw [add_comm u s, Complex.ofReal_add, h.clock_restrict.add (by simp) (by simp)]
  have hpost : τ (-((u + s : ℝ) : ℂ)) * τ s = τ (-(u : ℂ)) := by
    rw [← h.clock_restrict.add (by simp) (by simp), Complex.ofReal_add]
    congr 1
    abel
  simp only [add_sub_cancel_right, mul_apply_eq_comp, hpre]
  have he := congrArg (fun D : K →L[ℂ] K => D x) hpost
  rw [mul_apply_eq_comp] at he
  rw [he]
  exact (((τ (s : ℂ)).restrictScalars ℝ).map_smul (b.temporal u) _).symm

private theorem time_product (s : ℝ) (n : ℕ) (w : List Letter) :
    h.restrict.product n (w.map (timeLetter s)) Ψ = τ s (h.restrict.product n w Ψ) := by
  induction w with
  | nil =>
    simp only [List.map_nil, h.restrict.product_nil, one_apply_eq_self]
    exact (h.clock_restrict.fixed (by simp)).symm
  | cons b w ih =>
    simp only [List.map_cons, h.restrict.product_cons, mul_apply_eq_comp, ih]
    exact time_pulse hS hQ h s b (level_pos n) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

/-- The strong lift intertwines Wightman time translations with the real plane clock. -/
theorem time_intertwines (I : E →ₗᵢ[ℂ] K)
    (hI : ∀ w : List Letter, Tendsto (fun n => h.restrict.product n w Ψ) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W) (s : ℝ) (x : E) :
    I ((Transfer.translation hr had hw hW).op (ofSpaceTime s 0 0) x) = τ s (I x) := by
  let L := I.toContinuousLinearMap.comp ((Transfer.translation hr had hw hW).op (ofSpaceTime s 0 0))
  let R := (τ (s : ℂ)).comp I.toContinuousLinearMap
  have he : L = R := by
    apply ContinuousLinearMap.ext_on (Transfer.letter_total hr had hw hW)
    rintro _ ⟨w,rfl⟩
    change I ((Transfer.translation hr had hw hW).op (ofSpaceTime s 0 0)
      (A.vector (w.map Letter.entry))) = τ s (I (A.vector (w.map Letter.entry)))
    rw [Transfer.translation_word, timeWord_entries]
    exact tendsto_nhds_unique_of_eventuallyEq (hI (w.map (timeLetter s)))
      (((τ (s : ℂ)).continuous.tendsto _).comp (hI w))
      (Eventually.of_forall fun n => time_product hS hQ h s n w)
  exact DFunLike.congr_fun he x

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

theorem on_physical (a : Location G C B) (hΩ : G.vacuum = Ω)
    (D : Equator.Projection.Entire.System A (windows (5/4))) (hl : A.IsLocal) (hw : A.Represents W)
    (U : Translation H) (hT : U.Covariant G.net.alg) (hv : ∀ p, U.op p G.vacuum = G.vacuum)
    (hs : MagneticNet.Null.Spectrum U) (ht : ∀ s : ℝ, U.op (ofSpaceTime s 0 0) = C s) :
    ∃ I : E →ₗᵢ[ℂ] cyclic C Ω B,
      let Tm := Transfer.translation D.regular D.adjoint hw hM.2.2.2.1
      MagneticNet.LocalEmbedding
        (MagneticNet.ground D hl hw hM.2.2.2.1) G ((cyclic C Ω B).subtypeₗᵢ.comp I) ∧
      (∀ w : List Letter, Tendsto
        (fun n => h.restrict.product n w (origin C Ω B)) atTop
        (𝓝 (I (A.vector (w.map Letter.entry))))) ∧
      (∀ s x, (I (Tm.op (ofSpaceTime s 0 0) x)).val = U.op (ofSpaceTime s 0 0) (I x).val) ∧
      ∀ s x, (I (Tm.op (s,0,s) x)).val = U.op (s,0,s) (I x).val := by
  obtain ⟨I,hI,hlim⟩ := embedding hS hg hη hc hR hQ hline hM h a hΩ D hl hw
  let Tm := Transfer.translation D.regular D.adjoint hw hM.2.2.2.1
  have heq (s : ℝ) (x : E) :
      (I (Tm.op (ofSpaceTime s 0 0) x)).val = U.op (ofSpaceTime s 0 0) (I x).val := by
    unfold Tm
    rw [ht,time_intertwines hS hQ h I hlim D.regular D.adjoint hw hM.2.2.2.1,h.time_val (by simp)]
  exact ⟨I,hI,hlim,heq,MagneticNet.normal_translation D hl hw hM hI hT hv hs heq⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
