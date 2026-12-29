module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Unshift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Distant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Digit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Motion

/-! A single normalization prepares each distant discrete endpoint on both cuts. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Filter MeasureTheory
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Equator.Plane (place)
open Equator.Plane.Bridge (Config)
open Light.Plane (Whole Discrete family count InBox step step_norm wholePower vacuum)
open Light.Ultra (sections act)
open Recovery.Plane.Cone
open Recovery.Plane.Sheet.Mirror
open Position (transport offset2 transport_vacuum)
open Symmetry (Flip)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

local notation "σ" => Flip.swap.unitary hν
local notation "axis" => Fin.succ (0 : Fin 2)

private theorem axis_ne : axis ≠ 0 := Fin.succ_ne_zero _

private def offset (p r : ℕ) : Sweep.Site := offset2 0 false p + offset2 1 false r

private theorem far_val (p r : ℕ → ℕ) (ξ : sections (family ν)) (i : ℕ) :
    (far hν p r ξ).val i = transport hν (offset (p i) (r i)) (ξ.val i) := by
  rw [far, Position.travel_apply, Position.travel_apply]
  rw [show offset (p i) (r i) = offset2 0 false (p i) + offset2 1 false (r i) from rfl,
    Position.transport_add, mul_apply_eq_comp]

private theorem sides {t : ℕ → ℝ} {i p r : ℕ} {m n : ℤ} {B : Finset Sweep.Site} {S D : ℝ}
    (hB : InBox t S i B) (hm : |(m : ℝ)| ≤ D * Real.exp (t i))
    (hn : |(n : ℝ)| ≤ D * Real.exp (t i)) (hp : (S + D + 1) * Real.exp (t i) ≤ (p : ℝ))
    (hr : (S + D + 1) * Real.exp (t i) ≤ (r : ℝ)) (ht : 0 ≤ t i) :
    OnSide 0 false m (B.map (Equiv.addLeft (offset p r)).toEmbedding) ∧
      OnSide 0 false n ((B.map (Equiv.addLeft (offset p r)).toEmbedding).map Flip.swap.site.toEmbedding) := by
  have hp₀ := onSide_offset hB 0 false m p hm hp ht
  have hr₁ := onSide_offset hB 1 false n r hn hr ht
  have hz₀ : offset2 1 false r 0 = 0 := by simp [offset2]
  have hz₁ : offset2 0 false p 1 = 0 := by simp [offset2]
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hs := hp₀ _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    change place (offset2 0 false p + x) axis ≤ m - 1 at hs
    change place (offset p r + x) axis ≤ m - 1
    rw [place_coordinate, Pi.add_apply] at hs
    rw [place_coordinate]
    simpa only [offset, Pi.add_apply, hz₀, add_zero] using hs
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    have hs := hr₁ _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    change place (offset2 1 false r + v) (1 : Fin 2).succ ≤ n - 1 at hs
    change place (Flip.swap.site (offset p r + v)) axis ≤ n - 1
    rw [place_coordinate, Pi.add_apply] at hs
    rw [place_coordinate]
    change (offset p r + v) 1 ≤ n - 1
    simpa only [offset, Pi.add_apply, hz₁, zero_add] using hs

private def DampedBoth (m n : ℤ) (x : Whole ν) : Prop :=
  Word.Damped hν false axis m x ∧ Word.Damped hν false axis n (σ x)

private theorem swap_pow (k : ℕ) (x : Whole ν) : σ ((step hν ^ k) x) = (step hν ^ k) (σ x) := by
  have h : Commute ((σ).toLinearIsometry.toContinuousLinearMap) (step hν) :=
    ContinuousLinearMap.ext (Flip.swap.commute hν)
  exact DFunLike.congr_fun (h.pow_right k).eq x

private theorem moved_delay {m n : ℤ} {x : Whole ν} {C : ℝ} {d : Sweep.Site} {k : ℕ}
    (hx : DampedBoth hν m n ((C : ℂ)⁻¹ • transport hν d x)) (hk : 0 < k) :
    DampedBoth hν m n ((C : ℂ)⁻¹ • transport hν d ((step hν ^ k) x)) := by
  rw [Word.move_step, ← map_smul]
  refine ⟨Word.delay axis_ne (Assembly.tested_one hν false axis_ne m) hx.1 hk, ?_⟩
  rw [swap_pow]
  exact Word.delay axis_ne (Assembly.tested_one hν false axis_ne n) hx.2 hk

private theorem damped_insert {m : ℤ} {x : Whole ν} {K : ℝ} {k : ℕ} {B : Finset Sweep.Site}
    {X : Whole ν →L[ℂ] Whole ν}
    (hx : Word.Damped hν false axis m x) (hX : Light.Edge.Fixed hν B K X)
    (hside : OnSide 0 false m B) (hK : 0 < K) (hk : 0 < k) :
    Word.Damped hν false axis m ((step hν ^ k) ((K : ℂ)⁻¹ • X x)) :=
  ⟨k, _, hk, Word.apply_damped axis_ne
    (Assembly.tested_fixed hν hX hK false axis_ne m hside)
    (Assembly.tested_fixed_star hν hX hK false axis_ne m hside) hx, rfl⟩

private theorem moved_insert {m n : ℤ} {x : Whole ν} {C K : ℝ} {d : Sweep.Site}
    {k : ℕ} {B : Finset Sweep.Site} {T : Whole ν →L[ℂ] Whole ν}
    (hx : DampedBoth hν m n ((C : ℂ)⁻¹ • transport hν d x))
    (hT : Light.Edge.Fixed hν B K (transport hν d * T * transport hν (-d)))
    (hm : OnSide 0 false m B) (hn : OnSide 0 false n (B.map Flip.swap.site.toEmbedding))
    (hK : 0 < K) (hk : 0 < k) :
    DampedBoth hν m n (((C * K : ℝ) : ℂ)⁻¹ • transport hν d ((step hν ^ k) (T x))) := by
  let X := transport hν d * T * transport hν (-d)
  let Y := (σ).toLinearIsometry.toContinuousLinearMap * X * (σ).toLinearIsometry.toContinuousLinearMap
  let v := (C : ℂ)⁻¹ • transport hν d x
  have hY : Light.Edge.Fixed hν (B.map Flip.swap.site.toEmbedding) K Y :=
    Flip.swap.fixed_digit hν hT
  have hpush : (step hν ^ k) ((K : ℂ)⁻¹ • X v) =
      (((C * K : ℝ) : ℂ)⁻¹ • transport hν d ((step hν ^ k) (T x))) := by
    dsimp only [X, v]
    rw [map_smul, map_smul, map_smul, Word.move_apply, Word.move_step,
      Complex.ofReal_mul, mul_inv_rev, mul_smul]
  have hswap : σ (X v) = Y (σ v) := by
    change σ (X v) = σ (X (σ (σ v)))
    rw [Flip.twice]
  rw [← hpush]
  refine ⟨damped_insert hν hx.1 hT hm hK hk, ?_⟩
  change Word.Damped hν false axis n (σ ((step hν ^ k) ((K : ℂ)⁻¹ • X v)))
  rw [swap_pow, map_smul, hswap]
  exact damped_insert hν hx.2 hY hn hK hk

variable {U : Ultrafilter ℕ} {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {m n : ℕ → ℤ} {D : ℝ}
    (hm : ∀ᶠ i in U, |(m i : ℝ)| ≤ D * Real.exp (t i))
    (hn : ∀ᶠ i in U, |(n i : ℝ)| ≤ D * Real.exp (t i))

include ht hm hn in
private theorem distant {ξ : sections (family ν)} (hξ : Discrete hν t ξ) :
    ∃ C R : ℝ, 0 < C ∧ ∀ p r : ℕ → ℕ, Ray.Beyond U t R p → Ray.Beyond U t R r →
      ∀ᶠ i in U, DampedBoth hν (m i) (n i) ((C : ℂ)⁻¹ • transport hν (offset (p i) (r i)) (ξ.val i)) := by
  induction hξ with
  | vacuum =>
    refine ⟨1, 0, zero_lt_one, fun p r _ _ => .of_forall fun i => ?_⟩
    change DampedBoth hν (m i) (n i) (((1 : ℝ) : ℂ)⁻¹ • transport hν (offset (p i) (r i))
      (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure))
    rw [transport_vacuum, Complex.ofReal_one, inv_one, one_smul]
    refine ⟨Word.damped_vacuum (Assembly.tested_one hν false axis_ne (m i)), ?_⟩
    change Word.Damped hν false axis (n i) (σ (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure))
    rw [Flip.fixed]
    exact Word.damped_vacuum (Assembly.tested_one hν false axis_ne (n i))
  | @delay ξ _ s hs ih =>
    obtain ⟨C, R, hC, h⟩ := ih
    refine ⟨C, R, hC, fun p r hp hr => ?_⟩
    filter_upwards [h p r hp hr, (Ray.count_limit ht hs).eventually_gt_atTop 0] with i hi hk
    exact moved_delay hν hi hk
  | @insert ξ _ s hs T hT ih =>
    obtain ⟨C, R, hC, h⟩ := ih
    obtain ⟨S, K, _, hK, hread⟩ := hT
    refine ⟨C * K, max R (S + D + 1), mul_pos hC hK, fun p r hp hr => ?_⟩
    filter_upwards [h p r (Word.nearer (le_max_left _ _) hp) (Word.nearer (le_max_left _ _) hr),
      Word.nearer (le_max_right _ _) hp, Word.nearer (le_max_right _ _) hr, hm, hn,
      ht.eventually_ge_atTop 0, (Ray.count_limit ht hs).eventually_gt_atTop 0] with i hi hp' hr' hm' hn' ht' hk
    obtain ⟨B, hB, hX⟩ := hread i
    obtain ⟨hs₁, hs₂⟩ := sides hB hm' hn' hp' hr' ht'
    exact moved_insert hν hi (Position.fixed_transport hν (offset (p i) (r i)) hX) hs₁ hs₂ hK hk

include ht hm hn in
theorem prepared {ξ η : sections (family ν)} (hξ : Discrete hν t ξ) (hη : Discrete hν t η) :
    ∃ C E R : ℝ, 0 < C ∧ 0 < E ∧ ∀ p q r s : ℕ → ℕ,
      Ray.Beyond U t R p → Ray.Beyond U t R q → Ray.Beyond U t R r → Ray.Beyond U t R s →
      ∀ᶠ i in U, Both hν (m i) (n i) ((C : ℂ)⁻¹ • (far hν p r ξ).val i) ∧
        Both hν (m i) (n i) ((E : ℂ)⁻¹ • (far hν q s η).val i) := by
  obtain ⟨C, R₁, hC, h₁⟩ := distant hν ht hm hn hξ
  obtain ⟨E, R₂, hE, h₂⟩ := distant hν ht hm hn hη
  refine ⟨C, E, max R₁ R₂, hC, hE, fun p q r s hp hq hr hs => ?_⟩
  filter_upwards [h₁ p r (Word.nearer (le_max_left _ _) hp) (Word.nearer (le_max_left _ _) hr),
    h₂ q s (Word.nearer (le_max_right _ _) hq) (Word.nearer (le_max_right _ _) hs)] with i hxi heta
  rw [far_val, far_val]
  have hm' := Assembly.tested_one hν false axis_ne (m i)
  have hn' := Assembly.tested_one hν false axis_ne (n i)
  exact ⟨⟨Word.prepare axis_ne hm' hxi.1, Word.prepare axis_ne hn' hxi.2⟩,
    ⟨Word.prepare axis_ne hm' heta.1, Word.prepare axis_ne hn' heta.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
