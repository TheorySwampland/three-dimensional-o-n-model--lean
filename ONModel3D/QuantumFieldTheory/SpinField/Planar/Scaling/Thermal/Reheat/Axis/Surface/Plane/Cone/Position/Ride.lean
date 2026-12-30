module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Discrete
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Ride

/-! Any spatial shift bounded in physical coordinates carries a
discrete preparation to one at the same digit depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit place data)
open Equator.Plane.Bridge (Row place_zero)
open Recovery.Plane.Cone.Position (slide offset2)

open Recovery.Plane.Cone.Position (sandwich_bound)
open scoped Matrix.Norms.L2Operator

variable (β : Band)

theorem fixed_transport (d : Sweep.Site) {B : Finset Sweep.Site} {K : ℝ}
    {T : Whole β →L[ℂ] Whole β} (h : Edge.Fixed β B K T) :
    Edge.Fixed β (B.map (Equiv.addLeft d).toEmbedding) K
      (transport β d * T * transport β (-d)) := by
  obtain ⟨n,M,hm,rfl⟩ := h
  rw [digit_slide]
  exact shifted_block β d M hm

theorem transport_fixed_apply (d : Sweep.Site) (T : Whole β →L[ℂ] Whole β)
    (x : Whole β) :
    (transport β d * T * transport β (-d)) (transport β d x) =
      transport β d (T x) := by
  have h : transport β (-d) * transport β d = 1 := by
    simpa only [neg_neg] using transport_neg β (-d)
  change ((transport β d * T * transport β (-d)) * transport β d) x = _
  rw [mul_assoc, h, mul_one]
  rfl
private theorem transport_bound (d : Sweep.Site) : ‖transport β d‖ ≤ 1 :=
  spatial_opNorm_le β (place d) (place_zero d)

variable (b : ℕ → Band)

def translatedReading (d : ℕ → Sweep.Site) (T : Ultra.operators (family b)) :
    Ultra.operators (family b) :=
  ⟨fun n => transport (b n) (d n) * (T.val n : Whole (b n) →L[ℂ] Whole (b n)) * transport (b n) (-d n), by
    obtain ⟨K,hK⟩ := T.property
    exact ⟨K,fun n => (sandwich_bound (transport (b n) (d n)) (T.val n : Whole (b n) →L[ℂ] Whole (b n))
      (transport (b n) (-d n)) (transport_bound (b n) (d n)) (transport_bound (b n) (-d n))).trans (hK n)⟩⟩

private theorem ride_vacuum (d : ℕ → Sweep.Site) :
    ride b d (vacuum b) = vacuum b := by
  apply Subtype.ext
  funext n
  exact transport_vacuum (b n) (d n)

private theorem ride_heat (d : ℕ → Sweep.Site) (p : ℕ → ℕ) (ξ : Ultra.sections (family b)) :
    ride b d (Ultra.act (wholePower b p) ξ) =
      Ultra.act (wholePower b p) (ride b d ξ) := by
  apply Subtype.ext
  funext n
  exact DFunLike.congr_fun ((transport_step (b n) (d n)).pow_right (p n)).eq (ξ.val n)

private theorem ride_insert (d : ℕ → Sweep.Site) (T : Ultra.operators (family b))
    (ξ : Ultra.sections (family b)) :
    ride b d (Ultra.act T ξ) = Ultra.act (translatedReading b d T) (ride b d ξ) := by
  apply Subtype.ext
  funext n
  exact (transport_fixed_apply (b n) (d n) (T.val n) (ξ.val n)).symm

private theorem reading_bound {t : ℕ → ℝ} {d : ℕ → Sweep.Site}
    {R : ℝ} (hR : 0 < R) (hd : ∀ n i, |(d n i : ℝ)| ≤ R * Real.exp (t n))
    {T : Ultra.operators (family b)} (hT : FiniteReading b t T) :
    FiniteReading b t (translatedReading b d T) := by
  obtain ⟨S,K,hS,hK,h⟩ := hT
  refine ⟨R+S,K,add_pos hR hS,hK,fun n => ?_⟩
  obtain ⟨B,hB,hfix⟩ := h n
  refine ⟨B.map (Equiv.addLeft (d n)).toEmbedding,?_,fixed_transport (b n) (d n) hfix⟩
  intro x hx j
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  change |(((d n + y) j : ℤ) : ℝ)| ≤ (R+S) * Real.exp (t n)
  rw [Pi.add_apply,Int.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hd n j) (hB y hy j))

/-- A displacement bounded in physical units preserves discrete preparations.
Each translated insertion has the same matrix norm bound and a translated box. -/
theorem ride_discrete {t : ℕ → ℝ} {d : ℕ → Sweep.Site}
    {R : ℝ} (hR : 0 < R) (hd : ∀ n i, |(d n i : ℝ)| ≤ R * Real.exp (t n))
    {ξ : Ultra.sections (family b)} (hx : Discrete b t ξ) :
    Discrete b t (ride b d ξ) := by
  induction hx with
  | vacuum =>
    rw [ride_vacuum]
    exact .vacuum
  | delay hx hs ih =>
    rw [ride_heat]
    exact .delay ih hs
  | insert hx hs hT ih =>
    rw [ride_heat,ride_insert]
    exact .insert ih hs (reading_bound b hR hd hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position
end
