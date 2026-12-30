module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Lift

/-! Products of the two families of side readings and bounded
common digits span every physical vector once their span contains
the thermal vacuum on the split reference. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection

open Critical Filter MeasureTheory StatisticalMechanics
open Equator.Plane (mem_block)
open Equator.Plane.Bridge (Config)
open Equator.Loop.Time
open Equator.Loop.Time.Light
open Equator.Contact.Outer (sites)
open Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le)
open Planar.Recovery.Plane.Arm (side)
open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Arm.Intersection (closed_map)
open Law (Words root)
open scoped Topology InnerProductSpace

section Abstract

variable {β : ℕ → Length.Band} {V : Ultrafilter Index} {a : ℕ → Spacing} {X Y : Set ℂ} {hd : Disjoint X Y}

private theorem root_slot (D : Set ℂ) : Ultra.vector V (root β a X Y hd) ∈ slots β V a X Y hd D :=
  ⟨_, fun _ _ => 1, .of_forall fun _ => ⟨fun _ _ _ => rfl, fun _ => (one_mul _).symm⟩, rfl⟩

private theorem local_vacuum {S T : Set (ℕ → Reading)} (hS : Avoids V a Y S) (hT : Avoids V a X T)
    (hvac : Ultra.vector V (Surface.state β) ∈
      closed (applied (ops V S) (applied (ops V T) {Ultra.vector V (root β a X Y hd)})))
    {Q : Patch} {Z : Ultra.operators Wave.Layer} (hz : Wave.On V Q Z)
    (hq : ∀ᶠ p in V, Q.bits p ⊆ Law.bits a Y p) :
    Ultra.operator V Z (Ultra.vector V (Surface.state β)) ∈ closed (applied (ops V S) (slots β V a X Y hd X)) := by
  refine closed_map _ ?_ hvac
  rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩, rfl⟩
  have hcom : Commute (Magnetic.op V b) (Ultra.operator V Z) :=
    op_local hz hq (fun p w => (b p.1).abs_wave_le_one p w) (hS b hb)
  rw [← swap hcom]
  exact (Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span
    ⟨_, ⟨b, hb, rfl⟩, _, local_slot hz hq (read_slot (hT c hc) (root_slot X)), rfl⟩)

private theorem vacuum_symm {S T : Set (ℕ → Reading)}
    (h : Ultra.vector V (Surface.state β) ∈
      closed (applied (ops V S) (applied (ops V T) {Ultra.vector V (root β a X Y hd)}))) :
    Ultra.vector V (Surface.state β) ∈
      closed (applied (ops V T) (applied (ops V S) {Ultra.vector V (root β a Y X hd.symm)})) := by
  have he : applied (ops V S) (applied (ops V T) {Ultra.vector V (root β a X Y hd)}) ⊆
      applied (ops V T) (applied (ops V S) {Ultra.vector V (root β a Y X hd.symm)}) := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩, rfl⟩
    rw [root_symm β a X Y hd]
    exact ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, _, rfl, rfl⟩, swap (read_commute V c b) _⟩
  exact Submodule.topologicalClosure_mono (Submodule.span_mono he) h

private theorem common_mass {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a (X ∪ Y) f) :
    ‖Law.op V f hf (Ultra.vector V (Surface.state β))‖ = ‖Law.op V f hf (Ultra.vector V (root β a X Y hd))‖ := by
  unfold Law.op
  rw [Ultra.operator_vector, Ultra.operator_vector]
  refine tendsto_nhds_unique (Ultra.norm_vector V _) ((Ultra.norm_vector V _).congr' ?_)
  filter_upwards [ho] with p hp
  change ‖Law.row f p ((root β a X Y hd).val p)‖ = ‖Law.row f p ((Surface.state β).val p)‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let g (u : UniqueCFT.Entropy.Pattern (Patch.total p \ Law.bits a X p)) : ℝ :=
    (f p ((Planar.Recovery.Plane.Hole.Assembly.divide (Law.bits_le a X p)).symm (u, fun _ => false)))^2
  have hg (w : Words p) : g (Wave.rest (Law.bits a X p) w) = (f p w)^2 := by
    refine congrArg (· ^ 2) (hp _ _ (Planar.Recovery.Plane.Hole.Assembly.agree.mpr fun i hi => ?_))
    refine Planar.Recovery.Plane.Hole.Assembly.agree.mp (Planar.Recovery.Plane.Hole.Assembly.divide_rest (Law.bits_le a X p) _ _) i fun h => hi ?_
    rw [Law.bits_union]
    exact Finset.mem_union_left _ h
  have h := Law.reference_marginal β a X Y p hd g
  simp only [hg] at h
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (h.trans (Finset.sum_congr rfl fun w _ => ?_))
  · rw [Law.row_apply, Law.root_apply, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (Law.reference_nonneg ..), mul_comm]
  · rw [Law.row_apply]
    change _ = ‖(f p w : ℂ) * (√(Law.mass β p w) : ℂ)‖^2
    rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt (UniqueCFT.Entropy.weight_nonneg _ _), mul_comm]

private theorem local_controlled {Q : Patch} {Z : Ultra.operators Wave.Layer} (hz : Wave.On V Q Z)
    (hq : ∀ᶠ p in V, Q.bits p ⊆ Law.bits a Y p) :
    Controlled β V a X Y hd (Ultra.operator V Z (Ultra.vector V (Surface.state β))) := by
  refine ⟨‖Ultra.operator V Z‖, fun f hf ho => ?_⟩
  have hY : Law.Outside V a Y f := ho.mono fun p hp x y he => hp x y
    (Planar.Recovery.Plane.Hole.Assembly.agree.mpr fun i hi => Planar.Recovery.Plane.Hole.Assembly.agree.mp he i fun h => hi (by
      rw [Law.bits_union]; exact Finset.mem_union_right _ h))
  rw [swap (op_local hz hq hf hY), ← common_mass (β := β) (hd := hd) hf ho]
  exact (Ultra.operator V Z).le_opNorm _

end Abstract

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} (β : ℕ → Length.Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop) {a : ℕ → Spacing} (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "P" => realize β v₀ ht
local notation "N" => localNet β v₀ ht
local notation "Ω" => origin β v₀ ht

variable (hl : Law.Supported β hW ht)

include he hl in
/-- A local physical vector is prepared by matrices whose digits lie in the hole. -/
private theorem prepare {D : Set ℂ} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {A : Hilbert β v₀ ht →L[ℂ] Hilbert β v₀ ht} (hA : A ∈ N D) :
    ∃ (Q : Patch) (Z : Ultra.operators Wave.Layer), Wave.On V Q Z ∧
      (∀ᶠ p in V, Q.bits p ⊆ Law.bits a D p) ∧
        Ultra.operator V Z (Ultra.vector V (Surface.state β)) = P (A Ω) := by
  let Q := Rows.patch (sites t alignedPose D)
  have hQ := Rows.patch_fit v₀ (sites t alignedPose D)
  have hD' : UniqueCFT.Entropy.Sweep.Window D := ⟨hD.measurableSet, hb⟩
  have hloc := hl («P» := Q) hD hD' hQ (.of_forall fun _ => Finset.Subset.refl _)
  obtain ⟨Z, hz, hact⟩ := Lower.Far.localized_vector v₀ hQ hloc hA Ω
  refine ⟨Q, Z, hz, ?_, by rwa [realize_origin] at hact⟩
  filter_upwards [hQ] with p hp k hk
  exact (Law.mem_bits a D p k).mpr ⟨hp hk, (mem_aligned he hD' p.1 k.1).mp (mem_block.mp hk).1⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}

include he hl in
/-- Every physical vector is approximated by products of the two kinds of
side readings applied to bounded functions of the common record. -/
theorem physical {X Y : Set ℂ} (hd : Disjoint X Y) (hX : IsOpen X) (bX : Bornology.IsBounded X)
    (hY : IsOpen Y) (bY : Bornology.IsBounded Y)
    (cX : UniqueCFT.Modular.Cyclic (N X) Ω) (cY : UniqueCFT.Modular.Cyclic (N Y) Ω)
    (hvac : Ultra.vector V (Surface.state β) ∈
      closed (applied (ops V (side ρ π G a U Y)) (applied (ops V (side ρ π G a U X))
        {Ultra.vector V (root β a X Y hd)}))) (x : Hilbert β v₀ ht) :
    P x ∈ bounded β V a X Y hd (side ρ π G a U Y) (side ρ π G a U X) := by
  have hS : Avoids V a Y (side ρ π G a U Y) := fun b hb => side_outside v₀ hb.1
  have hT : Avoids V a X (side ρ π G a U X) := fun b hb => side_outside v₀ hb.1
  have all {S : Set (H V)} {A : VonNeumannAlgebra (Hilbert β v₀ ht)}
      (hc : UniqueCFT.Modular.Cyclic A Ω) (h : ∀ B ∈ A, P (B Ω) ∈ closed S) : P x ∈ closed S :=
    closure_minimal (s := Set.range fun B : A => B.val Ω) (t := {y | P y ∈ closed S})
      (by rintro _ ⟨B, rfl⟩; exact h B.val B.property)
      ((Submodule.isClosed_topologicalClosure _).preimage (P).continuous) (hc x)
  refine bounded_of_wide (wide_of_sides hS hT (all cY fun B hB => ?_) (all cX fun B hB => ?_))
    (all cY fun B hB => ?_)
  · obtain ⟨Q, Z, hz, hq, h⟩ := prepare β hW ht he hl hY bY hB
    exact h ▸ local_vacuum hS hT hvac hz hq
  · obtain ⟨Q, Z, hz, hq, h⟩ := prepare β hW ht he hl hX bX hB
    have h' := local_vacuum hT hS (vacuum_symm hvac) hz hq
    rw [← slots_symm β V a X Y hd] at h'
    exact h ▸ h'
  · obtain ⟨Q, Z, hz, hq, h⟩ := prepare β hW ht he hl hY bY hB
    exact h ▸ (Submodule.span ℂ _).le_topologicalClosure
      (Submodule.subset_span (local_controlled hz hq))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection
