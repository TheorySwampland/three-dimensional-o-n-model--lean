module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Full.Row.Omit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Predict.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Compress
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance

/-! Compress a thermal exterior diagonal by choosing its reading
after fixing the requested accuracy. Cyclicity then gives equality
on the full physical space whenever the diagonal preserves the
physical vacuum sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Diagonal

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Planar.Recovery.Plane (space vacuum)
open Planar.Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Planar.Recovery.Plane.Embedding (realVector)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong
open StatisticalMechanics.PhaseDiagram
open Planar.Recovery.Plane

open Set
open Equator.Contact.Outer (sites)
open Light.Recover (pullback)
open Light.Plane (nested nested_le)
open Magnetic (op op_self)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Arm.Diagonal (net generators mem_net)


open Light.Recover (pullback_inner)
open Light.Ultra (vector)
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip)
open Planar.Recovery.Plane.Arm (side)
open Planar.Recovery.Plane.Arm.Diagonal (vector_eq_of_error)

section whole

variable (β : ℕ → Band)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- Physical vectors only see the row limits of the diagonal. -/
theorem whole (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (c : ℕ → Reading)
    (hc : Tendsto (fun i => ‖(c i).lattice (XY.freeState (β i)) - Full.limit β W i f hf‖) U (𝓝 0)) :
    pullback (realize β (nested_le U hW) ht) (Law.op (nested U W) f hf)
        (origin β (nested_le U hW) ht) =
      pullback (realize β (nested_le U hW) ht) (Magnetic.op (nested U W) c)
        (origin β (nested_le U hW) ht) := by
  apply ext_inner_left ℂ
  intro x
  let B := embed β (nested_le U hW)
  have hv : B (vector U (Surface.Plane.vacuum β)) = vector (nested U W) (state β) :=
    embed_vacuum β (nested_le U hW)
  rw [pullback_inner, pullback_inner, realize_origin, row_vector (nested_le U hW) c,
    ← embed_toWhole β hW ht x, LinearIsometry.inner_map_map, ← hv, Law.op,
    ← pullback_inner, genuine_pullback β hW, Light.Ultra.operator_vector]
  apply congrArg (inner ℂ _)
  refine (vector_eq_of_error _ _ ?_).symm
  exact hc

end whole

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => realize β v₀ τ
local notation "N" => localNet β v₀ τ
local notation "H" => Hilbert β v₀ τ
local notation "Ω" => origin β v₀ τ

variable {J : space μ →ₗᵢ[ℂ] Hilbert β (nested_le U hW) (ht.mono_left hu)}
    (l : Link ρ β μ π G (nested_le U hW) (ht.mono_left hu) J)
    (hg₀ : Generation t (realize β (nested_le U hW) (ht.mono_left hu))) (hi : Opening.Expands r)

local notation "D₀" => net P N J

include r hS hβ he l hg₀ hi

set_option maxHeartbeats 1200000 in
theorem compress {X : Set ℂ} (hX : IsOpen X) (hx : X.Nonempty) (hb : Bornology.IsBounded X)
    (hreg : Opening.Regular ρ β μ π G a X) (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a X f) :
    ∃ b ∈ side ρ π G a U X, pullback P (Law.op V f hf) = pullback P (Magnetic.op V b) ∧
      Reduces P D₀ (Magnetic.op V b) := by
  classical
  obtain ⟨c,hstay,hce⟩ := Full.select_outside hβ
    (Opening.Buffer.screens (Guard.slit_of_twist Current.bounded_twist)) hu hW (.inl hb) f hf ho
  have hzero := whole β hW τ f hf c hce
  obtain ⟨y₀, hy₀⟩ := Margin.magnetic r hS hβ hu hW ht he l c
  obtain ⟨x, hx₀, hxJ, hxb, hp, _⟩ := Action.weak_record r hS hβ hu l hreg c hstay
  have hyx : y₀ = realVector x hx₀ := by
    apply ext_inner_left ℂ
    intro y
    rw [← hp y, ← (J).inner_map_map, hy₀, pullback_inner, realize_origin]
  let F := Recovery.Block.Refresh.clip ∘ hxJ.mk x
  have hFm : Measurable[Footprint.J μ (closure X)ᶜ] F :=
    measurable_clip.comp hxJ.stronglyMeasurable_mk.measurable
  have hxF : ⇑x =ᵐ[μ.toMeasure] F := by
    filter_upwards [hxJ.ae_eq_mk, hxb] with φ h h'
    rw [h] at h'
    exact h.trans (clip_eq h').symm
  obtain ⟨b, hbs, hsq⟩ := Predict.recover r hS hβ hreg hFm fun φ => clip_bound _
  obtain ⟨w, hw, hxw⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx₀
  let F' := Recovery.Block.Refresh.clip ∘ w
  have hxF' : ⇑x =ᵐ[μ.toMeasure] F' := by
    filter_upwards [hxw, hxb] with φ h h'
    rw [h] at h'
    exact h.trans (clip_eq h').symm
  have hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - F' (G ξ))^2 ∂ρ) U (𝓝 0) := by
    refine (hsq.limit.mono_left hu).congr fun i => integral_congr_ae ?_
    filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp (hxF.symm.trans hxF')] with ξ hξ
    change ((b i).value (π i ξ) - F (G ξ))^2 = _
    rw [show F (G ξ) = F' (G ξ) from hξ]
  have hside : b ∈ side ρ π G a U X := ⟨.of_forall fun i k hk => hbs i k hk, F',
    measurable_clip.comp hw.measurable, fun _ => clip_bound _, hlim⟩
  have hred : Reduces P D₀ (Magnetic.op V b) := exterior r hS hβ hu hW ht he l hg₀ hi hX hx
    hside.1 (measurable_clip.comp hw.measurable) (fun _ => clip_bound _) hlim
  have hvec : ⇑(realVector x hx₀).val =ᵐ[μ.toMeasure] fun φ => (F' φ : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLp' x).trans (hxF'.fun_comp Complex.ofRealCLM)
  have hact : pullback P (Magnetic.op V b) Ω = J (realVector x hx₀) := by
    apply pullback_vector
    rw [realize_origin]
    exact l.represented_along b (realVector x hx₀) hvec hlim
  have hdense : Dense {y : Hilbert β v₀ τ | ∃ A ∈ N X, y = A Ω} := by
    intro y
    refine closure_mono ?_ (l.ambient.cyclic X hX hx y)
    rintro _ ⟨A, rfl⟩
    exact ⟨A.val, A.property, rfl⟩
  refine ⟨b, hside, orbit_ext (Law.remote β hW τ he l.localized hX hb f hf ho)
    (remote hu hW ht he l hX hb hside.1) hdense ?_, hred⟩
  rw [hzero, hact, ← hyx, hy₀]

set_option maxHeartbeats 950000 in
theorem reduces_of_range {Y : Set ℂ} (hY : IsOpen Y) (hy : Y.Nonempty) (hb : Bornology.IsBounded Y)
    (hreg : Opening.Regular ρ β μ π G a Y) (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a Y f) (h : Law.op V f hf (P Ω) ∈ Set.range P) :
    ∃ b ∈ side ρ π G a U Y, Reduces P D₀ (Magnetic.op V b) ∧ Reduces P D₀ (Law.op V f hf) ∧
      ∀ x, Law.op V f hf (P x) = Magnetic.op V b (P x) := by
  obtain ⟨b, hbs, hcomp, hred⟩ := compress r hS hβ hu hW ht he l hg₀ hi hY hy hb hreg f hf ho
  obtain ⟨x₀, hx₀⟩ := h
  have hdense : Dense {x : Hilbert β v₀ τ | ∃ A ∈ N Y, x = A Ω} := by
    intro x
    refine closure_mono ?_ (l.ambient.cyclic Y hY hy x)
    rintro _ ⟨A, rfl⟩
    exact ⟨A.val, A.property, rfl⟩
  have hsq : pullback P (Law.op V f hf * Law.op V f hf) ∈ (N Y).commutant := by
    rw [Law.op_mul]
    exact Law.remote β hW τ he l.localized hY hb _ _ (ho.mul ho)
  have hf' : Reduces P D₀ (Law.op V f hf) := Reduces.of_vacuum hdense (Law.op_self V f hf)
    (Law.remote β hW τ he l.localized hY hb f hf ho) hsq hx₀.symm (hcomp.symm ▸ hred.mem)
  exact ⟨b, hbs, hred, hf', fun x => by rw [hf'.act, hred.act, hcomp]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Diagonal
end
