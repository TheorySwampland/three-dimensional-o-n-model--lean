module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Unshift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Discrete
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Motion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Prepare

/-! Produce distant translated vectors with damped mirror words on
both coordinate axes, by induction on the physical word. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open UniqueCFT.Entropy
open Ultra (sections act)
open Cone
open Cone.Position (transport transport_vacuum)
open Recovery.Plane.Cone.Position (offset2)
open Recovery.Plane.Cone.Ray (Beyond count_limit)
open Recovery.Plane.Sheet.Mirror (OnSide)
open Recovery.Plane.Sheet.Mirror.Word (nearer)
open Lower.Corner (sides offset)
open Lower.Symmetry (Flip)
open Mirror

section

variable (β : Band)
local notation "σ" => Symmetry.unitary Flip.swap β
local notation "axis" => Fin.succ (0 : Fin 2)
private theorem axis_ne : axis ≠ 0 := Fin.succ_ne_zero _

private def DampedBoth (m n : ℤ) (x : Whole β) : Prop :=
  Word.Damped β false axis m x ∧ Word.Damped β false axis n (σ x)

private theorem swap_pow (k : ℕ) (x : Whole β) : σ ((step β ^ k) x) = (step β ^ k) (σ x) := by
  have h : Commute ((σ).toLinearIsometry.toContinuousLinearMap) (step β) :=
    ContinuousLinearMap.ext (Symmetry.commute Flip.swap β)
  exact DFunLike.congr_fun (h.pow_right k).eq x

private theorem moved_delay {m n : ℤ} {x : Whole β} {C : ℝ} {d : Sweep.Site} {k : ℕ}
    (hx : DampedBoth β m n ((C : ℂ)⁻¹ • transport β d x)) (hk : 0 < k) :
    DampedBoth β m n ((C : ℂ)⁻¹ • transport β d ((step β ^ k) x)) := by
  rw [Word.move_step, ← map_smul]
  refine ⟨Word.delay axis_ne (Assembly.tested_one β false axis_ne m) hx.1 hk, ?_⟩
  rw [swap_pow]
  exact Word.delay axis_ne (Assembly.tested_one β false axis_ne n) hx.2 hk

private theorem damped_insert {m : ℤ} {x : Whole β} {K : ℝ} {k : ℕ} {B : Finset Sweep.Site}
    {X : Whole β →L[ℂ] Whole β}
    (hx : Word.Damped β false axis m x) (hX : Edge.Fixed β B K X)
    (hside : OnSide 0 false m B) (hK : 0 < K) (hk : 0 < k) :
    Word.Damped β false axis m ((step β ^ k) ((K : ℂ)⁻¹ • X x)) :=
  ⟨k, _, hk, Word.apply_damped axis_ne
    (Assembly.tested_fixed β hX hK false axis_ne m hside)
    (Assembly.tested_fixed_star β hX hK false axis_ne m hside) hx, rfl⟩

private theorem moved_insert {m n : ℤ} {x : Whole β} {C K : ℝ} {d : Sweep.Site}
    {k : ℕ} {B : Finset Sweep.Site} {T : Whole β →L[ℂ] Whole β}
    (hx : DampedBoth β m n ((C : ℂ)⁻¹ • transport β d x))
    (hT : Edge.Fixed β B K (transport β d * T * transport β (-d)))
    (hm : OnSide 0 false m B) (hn : OnSide 0 false n (B.map Flip.swap.site.toEmbedding))
    (hK : 0 < K) (hk : 0 < k) :
    DampedBoth β m n (((C * K : ℝ) : ℂ)⁻¹ • transport β d ((step β ^ k) (T x))) := by
  let X := transport β d * T * transport β (-d)
  let Y := (σ).toLinearIsometry.toContinuousLinearMap * X * (σ).toLinearIsometry.toContinuousLinearMap
  let v := (C : ℂ)⁻¹ • transport β d x
  have hY : Edge.Fixed β (B.map Flip.swap.site.toEmbedding) K Y :=
    Symmetry.fixed_digit Flip.swap β hT
  have hpush : (step β ^ k) ((K : ℂ)⁻¹ • X v) =
      (((C * K : ℝ) : ℂ)⁻¹ • transport β d ((step β ^ k) (T x))) := by
    dsimp only [X, v]
    rw [map_smul, map_smul, map_smul, Word.move_apply, Word.move_step,
      Complex.ofReal_mul, mul_inv_rev, mul_smul]
  have hswap : σ (X v) = Y (σ v) := by
    change σ (X v) = σ (X (σ (σ v)))
    rw [Symmetry.twice]
  rw [← hpush]
  refine ⟨damped_insert β hx.1 hT hm hK hk, ?_⟩
  change Word.Damped β false axis n (σ ((step β ^ k) ((K : ℂ)⁻¹ • X v)))
  rw [swap_pow, map_smul, hswap]
  exact damped_insert β hx.2 hY hn hK hk

end

variable (χ : ℕ → Band)
local notation "axis" => Fin.succ (0 : Fin 2)

private theorem far_val (p r : ℕ → ℕ) (ξ : sections (family χ)) (i : ℕ) :
    (far χ p r ξ).val i = transport (χ i) (offset (p i) (r i)) (ξ.val i) := by
  rw [far, Position.travel_apply, Position.travel_apply]
  rw [show offset (p i) (r i) = offset2 0 false (p i) + offset2 1 false (r i) from rfl,
    Position.transport_add, mul_apply_eq_comp]

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {m n : ℕ → ℤ} {D : ℝ}
    (hm : ∀ᶠ i in U, |(m i : ℝ)| ≤ D * Real.exp (t i))
    (hn : ∀ᶠ i in U, |(n i : ℝ)| ≤ D * Real.exp (t i))

include ht hm hn in
private theorem distant {ξ : sections (family χ)} (hξ : Discrete χ t ξ) :
    ∃ C R : ℝ, 0 < C ∧ ∀ p r : ℕ → ℕ, Beyond U t R p → Beyond U t R r →
      ∀ᶠ i in U, DampedBoth (χ i) (m i) (n i) ((C : ℂ)⁻¹ • transport (χ i) (offset (p i) (r i)) (ξ.val i)) := by
  induction hξ with
  | vacuum =>
    refine ⟨1, 0, zero_lt_one, fun p r _ _ => .of_forall fun i => ?_⟩
    change DampedBoth (χ i) (m i) (n i) (((1 : ℝ) : ℂ)⁻¹ • transport (χ i) (offset (p i) (r i))
      (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face (XY.freeState (χ i)).toMeasure))
    rw [transport_vacuum, Complex.ofReal_one, inv_one, one_smul]
    refine ⟨Word.damped_vacuum (Assembly.tested_one (χ i) false axis_ne (m i)), ?_⟩
    change Word.Damped (χ i) false axis (n i) (Symmetry.unitary Flip.swap (χ i) (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face (XY.freeState (χ i)).toMeasure))
    rw [Symmetry.fixed]
    exact Word.damped_vacuum (Assembly.tested_one (χ i) false axis_ne (n i))
  | @delay ξ _ s hs ih =>
    obtain ⟨C, R, hC, h⟩ := ih
    refine ⟨C, R, hC, fun p r hp hr => ?_⟩
    filter_upwards [h p r hp hr, (count_limit ht hs).eventually_gt_atTop 0] with i hi hk
    exact moved_delay (χ i) hi hk
  | @insert ξ _ s hs T hT ih =>
    obtain ⟨C, R, hC, h⟩ := ih
    obtain ⟨S, K, _, hK, hread⟩ := hT
    refine ⟨C * K, max R (S + D + 1), mul_pos hC hK, fun p r hp hr => ?_⟩
    filter_upwards [h p r (nearer (le_max_left _ _) hp) (nearer (le_max_left _ _) hr),
      nearer (le_max_right _ _) hp, nearer (le_max_right _ _) hr, hm, hn,
      ht.eventually_ge_atTop 0, (count_limit ht hs).eventually_gt_atTop 0] with i hi hp' hr' hm' hn' ht' hk
    obtain ⟨B, hB, hX⟩ := hread i
    obtain ⟨hs₁, hs₂⟩ := sides hB hm' hn' hp' hr' ht'
    exact moved_insert (χ i) hi (Position.fixed_transport (χ i) (offset (p i) (r i)) hX) hs₁ hs₂ hK hk

include ht hm hn in
theorem prepared {ξ η : sections (family χ)} (hξ : Discrete χ t ξ) (hη : Discrete χ t η) :
    ∃ C E R : ℝ, 0 < C ∧ 0 < E ∧ ∀ p q r s : ℕ → ℕ,
      Beyond U t R p → Beyond U t R q → Beyond U t R r → Beyond U t R s →
      ∀ᶠ i in U, Both (χ i) (m i) (n i) ((C : ℂ)⁻¹ • (far χ p r ξ).val i) ∧
        Both (χ i) (m i) (n i) ((E : ℂ)⁻¹ • (far χ q s η).val i) := by
  obtain ⟨C, R₁, hC, h₁⟩ := distant χ ht hm hn hξ
  obtain ⟨E, R₂, hE, h₂⟩ := distant χ ht hm hn hη
  refine ⟨C, E, max R₁ R₂, hC, hE, fun p q r s hp hq hr hs => ?_⟩
  filter_upwards [h₁ p r (nearer (le_max_left _ _) hp) (nearer (le_max_left _ _) hr),
    h₂ q s (nearer (le_max_right _ _) hq) (nearer (le_max_right _ _) hs)] with i hxi heta
  rw [far_val, far_val]
  have hm' := Assembly.tested_one (χ i) false axis_ne (m i)
  have hn' := Assembly.tested_one (χ i) false axis_ne (n i)
  exact ⟨⟨Word.prepare axis_ne hm' hxi.1, Word.prepare axis_ne hn' hxi.2⟩,
    ⟨Word.prepare axis_ne hm' heta.1, Word.prepare axis_ne hn' heta.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner
end
