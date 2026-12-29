module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Physical.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Pullback
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Lift

/-! If the vacuum is a sum of products of side readings on the split
law, every physical vector is a sum of such products with bounded
coefficients of the common record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane (mem_block)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Plane (nested nested_le localNet)
open Scaling.Recovery.Plane.Arm.Exhaust (mem_aligned)
open Hole (Reading)
open Law (Words root reference)
open scoped Topology InnerProductSpace

section Abstract

variable {V : Ultrafilter Index} {a : ℕ → Spacing} {X Y : Set ℂ} {hd : Disjoint X Y}

private theorem closed_map {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {S T : Set K}
    (A : K →L[ℂ] K) (h : ∀ x ∈ S, A x ∈ closed T) {x : K} (hx : x ∈ closed S) : A x ∈ closed T :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le (p := (closed T).comap A.toLinearMap) |>.mpr h)
    ((Submodule.isClosed_topologicalClosure _).preimage A.continuous) hx

private theorem root_slot (D : Set ℂ) : Ultra.vector V (root a X Y hd) ∈ slots V a X Y hd D :=
  ⟨_, fun _ _ => 1, .of_forall fun _ => ⟨fun _ _ _ => rfl, fun _ => (one_mul _).symm⟩, rfl⟩

private theorem local_vacuum {S T : Set (ℕ → Reading)} (hS : Avoids V a Y S) (hT : Avoids V a X T)
    (hvac : Ultra.vector V Wave.state ∈
      closed (applied (ops V S) (applied (ops V T) {Ultra.vector V (root a X Y hd)})))
    {Q : Patch} {Z : Ultra.operators Wave.Layer} (hz : Wave.On V Q Z)
    (hq : ∀ᶠ p in V, Q.bits p ⊆ Law.bits a Y p) :
    Ultra.operator V Z (Ultra.vector V Wave.state) ∈ closed (applied (ops V S) (slots V a X Y hd X)) := by
  refine closed_map _ ?_ hvac
  rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩, rfl⟩
  have hcom : Commute (Magnetic.op V b) (Ultra.operator V Z) :=
    op_local hz hq (fun p w => (b p.1).abs_wave_le_one p w) (hS b hb)
  rw [← swap hcom]
  exact (Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span
    ⟨_, ⟨b, hb, rfl⟩, _, local_slot hz hq (read_slot (hT c hc) (root_slot X)), rfl⟩)

private theorem vacuum_symm {S T : Set (ℕ → Reading)}
    (h : Ultra.vector V Wave.state ∈
      closed (applied (ops V S) (applied (ops V T) {Ultra.vector V (root a X Y hd)}))) :
    Ultra.vector V Wave.state ∈
      closed (applied (ops V T) (applied (ops V S) {Ultra.vector V (root a Y X hd.symm)})) := by
  have he : applied (ops V S) (applied (ops V T) {Ultra.vector V (root a X Y hd)}) ⊆
      applied (ops V T) (applied (ops V S) {Ultra.vector V (root a Y X hd.symm)}) := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, _, ⟨_, ⟨c, hc, rfl⟩, _, rfl, rfl⟩, rfl⟩
    rw [root_symm a X Y hd]
    exact ⟨_, ⟨c, hc, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, _, rfl, rfl⟩, swap (read_commute V c b) _⟩
  exact Submodule.topologicalClosure_mono (Submodule.span_mono he) h

private theorem common_mass {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a (X ∪ Y) f) :
    ‖Law.op V f hf (Ultra.vector V Wave.state)‖ = ‖Law.op V f hf (Ultra.vector V (root a X Y hd))‖ := by
  unfold Law.op
  rw [Ultra.operator_vector, Ultra.operator_vector]
  refine tendsto_nhds_unique (Ultra.norm_vector V _) ((Ultra.norm_vector V _).congr' ?_)
  filter_upwards [ho] with p hp
  change ‖Law.row f p ((root a X Y hd).val p)‖ = ‖Law.row f p (Wave.state.val p)‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let g (u : UniqueCFT.Entropy.Pattern (Patch.total p \ Law.bits a X p)) : ℝ :=
    (f p ((Hole.Assembly.divide (Law.bits_le a X p)).symm (u, fun _ => false)))^2
  have hg (w : Words p) : g (Wave.rest (Law.bits a X p) w) = (f p w)^2 := by
    refine congrArg (· ^ 2) (hp _ _ (Hole.Assembly.agree.mpr fun i hi => ?_))
    refine Hole.Assembly.agree.mp (Hole.Assembly.divide_rest (Law.bits_le a X p) _ _) i fun h => hi ?_
    rw [Law.bits_union]
    exact Finset.mem_union_left _ h
  have h := Law.reference_marginal a X Y p hd g
  simp only [hg] at h
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (h.trans (Finset.sum_congr rfl fun w _ => ?_))
  · rw [Law.row_apply, Law.root_apply, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (Law.reference_nonneg ..), mul_comm]
  · rw [Law.row_apply]
    change _ = ‖(f p w : ℂ) * (√(Law.mass p w) : ℂ)‖^2
    rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.sq_sqrt (UniqueCFT.Entropy.weight_nonneg _ _), mul_comm]

private theorem local_controlled {Q : Patch} {Z : Ultra.operators Wave.Layer} (hz : Wave.On V Q Z)
    (hq : ∀ᶠ p in V, Q.bits p ⊆ Law.bits a Y p) :
    Controlled V a X Y hd (Ultra.operator V Z (Ultra.vector V Wave.state)) := by
  refine ⟨‖Ultra.operator V Z‖, fun f hf ho => ?_⟩
  have hY : Law.Outside V a Y f := ho.mono fun p hp x y he => hp x y
    (Hole.Assembly.agree.mpr fun i hi => Hole.Assembly.agree.mp he i fun h => hi (by
      rw [Law.bits_union]; exact Finset.mem_union_right _ h))
  rw [swap (op_local hz hq hf hY), ← common_mass (hd := hd) hf ho]
  exact (Ultra.operator V Z).le_opNorm _

end Abstract

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {ν : ProbabilityMeasure Config}
    (hν : IsFreeBoundaryState betaChi ν) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop) {a : ℕ → Spacing} (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "P" => Light.Plane.realize hν v₀ ht
local notation "N" => localNet hν v₀ ht
local notation "Ω" => Light.Plane.origin hν v₀ ht

include he in
/-- A local physical vector is prepared by matrices whose digits lie in the hole. -/
private theorem prepare {D : Set ℂ} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {A : Light.Plane.Hilbert hν v₀ ht →L[ℂ] Light.Plane.Hilbert hν v₀ ht} (hA : A ∈ N D) :
    ∃ (Q : Patch) (Z : Ultra.operators Wave.Layer), Wave.On V Q Z ∧
      (∀ᶠ p in V, Q.bits p ⊆ Law.bits a D p) ∧
        Ultra.operator V Z (Ultra.vector V Wave.state) = P (A Ω) := by
  let Q := Rows.patch (sites t alignedPose D)
  have hQ := Rows.patch_fit v₀ (sites t alignedPose D)
  have hD' : UniqueCFT.Entropy.Sweep.Window D := ⟨hD.measurableSet, hb⟩
  have hloc := Lower.Surface.ExteriorTest.localized («P» := Q)
    (Lower.Duality.exterior_actual hν hW ht) hD hD' hQ (.of_forall fun _ => Finset.Subset.refl _)
  obtain ⟨Z, hz, hact⟩ := Lower.Far.localized_vector v₀ hQ hloc hA Ω
  refine ⟨Q, Z, hz, ?_, by rwa [Light.Plane.realize_origin] at hact⟩
  filter_upwards [hQ] with p hp k hk
  exact (Law.mem_bits a D p k).mpr ⟨hp hk, (mem_aligned he hD' p.1 k.1).mp (mem_block.mp hk).1⟩

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}

include he in
/-- Every physical vector is approximated by products of the two kinds of
side readings applied to bounded functions of the common record. -/
theorem physical {X Y : Set ℂ} (hd : Disjoint X Y) (hX : IsOpen X) (bX : Bornology.IsBounded X)
    (hY : IsOpen Y) (bY : Bornology.IsBounded Y)
    (cX : UniqueCFT.Modular.Cyclic (N X) Ω) (cY : UniqueCFT.Modular.Cyclic (N Y) Ω)
    (hvac : Ultra.vector V Wave.state ∈
      closed (applied (ops V (side ρ π G a U Y)) (applied (ops V (side ρ π G a U X))
        {Ultra.vector V (root a X Y hd)}))) (x : Light.Plane.Hilbert hν v₀ ht) :
    P x ∈ bounded V a X Y hd (side ρ π G a U Y) (side ρ π G a U X) := by
  have hS : Avoids V a Y (side ρ π G a U Y) := fun b hb => side_outside v₀ hb.1
  have hT : Avoids V a X (side ρ π G a U X) := fun b hb => side_outside v₀ hb.1
  have all {S : Set (H V)} {A : VonNeumannAlgebra (Light.Plane.Hilbert hν v₀ ht)}
      (hc : UniqueCFT.Modular.Cyclic A Ω) (h : ∀ B ∈ A, P (B Ω) ∈ closed S) : P x ∈ closed S :=
    closure_minimal (s := Set.range fun B : A => B.val Ω) (t := {y | P y ∈ closed S})
      (by rintro _ ⟨B, rfl⟩; exact h B.val B.property)
      ((Submodule.isClosed_topologicalClosure _).preimage (P).continuous) (hc x)
  refine bounded_of_wide (wide_of_sides hS hT (all cY fun B hB => ?_) (all cX fun B hB => ?_))
    (all cY fun B hB => ?_)
  · obtain ⟨Q, Z, hz, hq, h⟩ := prepare hν hW ht he hY bY hB
    exact h ▸ local_vacuum hS hT hvac hz hq
  · obtain ⟨Q, Z, hz, hq, h⟩ := prepare hν hW ht he hX bX hB
    have h' := local_vacuum hT hS (vacuum_symm hvac) hz hq
    rw [← slots_symm V a X Y hd] at h'
    exact h ▸ h'
  · obtain ⟨Q, Z, hz, hq, h⟩ := prepare hν hW ht he hY bY hB
    exact h ▸ (Submodule.span ℂ _).le_topologicalClosure
      (Submodule.subset_span (local_controlled hz hq))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
