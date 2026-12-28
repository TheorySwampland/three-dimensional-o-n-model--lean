module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Window
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Region

/-! Both finite graphs admit the same ordinary word estimates.
The source is outside every enlarged cell and may also serve
as the coordinate of the deleted field site. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen

open Critical
open Arrival (place)
open NonGaussian.Bridge (response response_nonneg freeGraph)
open NonGaussian.Bridge.Prediction (region mem_region)
open NonGaussian.Height (enlarged enlarged_wide)
open Current.Twist.Row.Displace (Context)
open Current.Twist.Row.Jump (full mean)
open Weak (target ghost level reach)
open Ring.Patch (oneRoot)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {S : Finset I}
    {N s t n i l H : ℕ} {π : ↥(box N) → I} {β : Band}
    {K B δ : ℝ}

def Available (G : NonGaussian.Bridge.Graph I E) (π : ↥(box N) → I) (S : Finset I)
    (β : Band) (l s : ℕ) : Prop :=
  ∀ w p, Frame G π S p w (l*s) → ∀ q : I → ℝ, 0 ≤ q → q ≤ 1 →
    Linear.Clear (q ∘ π) w (l*s) →
    Context G q p (π ∘ place N w) β (box (l*s)) ∧ full G q (π ∘ place N w) β s

theorem available_free (β : Band) (hl : 4 ≤ l) (s N : ℕ) (S : Finset ↥(box N)) :
    Available (freeGraph (in_band β.property).1.le (box N)) id S β l s := by
  intro w p hp q hq hq' hc
  exact ⟨Context.identified (π := id) (β := β) hp hq hq' hc,
    Remote.clear (in_band β.property) hc
      (Nat.mul_le_mul_right _ (by omega : 3 ≤ l)) le_rfl⟩

theorem available_wire (h : Cover H) (hH : 1 ≤ H) (hl : H+3 ≤ l)
    (hi : Weak.Peak β i) {R : Finset ↥(box N)} (hR : R.Nontrivial)
    (S : Finset (Option ↥(box N))) :
    Available (Ring.identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot R))
      (oneRoot R) S β l (2^i) := by
  intro w p hp q hq hq' hc
  exact ⟨Context.identified hp hq hq' hc,h.full hH hl β.property hi hq' hR hc hp⟩

theorem family (h : Cover H) (hH : 1 ≤ H) (hl : H+3 ≤ l)
    (hi : Weak.Peak β i)
    (he : ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      {G : NonGaussian.Bridge.Graph I E} {π : ↥(box N) → I} {S : Finset I},
      Available G π S β l (2^i) → Estimate G π S β K B δ l (2^i) t) :
    Family (in_band β.property).1.le K B δ N l (2^i) t :=
  ⟨fun S => he (available_free β (by omega) _ _ S),
    fun _ hR S => he (available_wire h hH hl hi hR S)⟩

theorem room (hl : 4 ≤ l) (hd : H * 2^n ≤ s)
    (y : Site) (hy : y ∈ box (3*s)) : region y (H*2^n) ⊆ box (l*s) := by
  intro z hz
  have h := Nat.mul_le_mul_right s hl
  have hu := (Nat.cast_le (α := ℝ)).mpr (show H * 2^n + 3*s ≤ l*s by omega)
  rw [Nat.cast_add] at hu
  exact mem_box_norm.mpr ((norm_le_norm_sub_add z y).trans
    ((add_le_add (mem_box_norm.mp (mem_region.mp hz)) (mem_box_norm.mp hy)).trans hu))

theorem outside (hl : 4 ≤ l) (hd : (H+5)*2^n ≤ s)
    (y : Site) (hy : y ∈ box (3*s)) {z : Site} (hz : z ∉ box (l*s)) :
    ¬ enlarged ((H:ℝ)+1) n y z := by
  intro he
  refine hz (room hl hd y hy (NonGaussian.Height.Local.inside_region ?_))
  apply (enlarged_wide he).mono
  push_cast
  exact le_of_eq (by ring)

variable {p : I → Site} {w : Site} {q : I → ℝ} {x : I}
    {h f v : ℝ} {hh : 0 ≤ h}

/-- A strict failure of the field test forces a nonzero
ordinary endpoint sum, even with a completely erased exterior. -/
theorem positive_sum (hl : 1 ≤ l)
    (hp : Frame G π S p w (l*s)) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hc : Linear.Clear (q ∘ π) w (l*s)) (hx : p x ∉ box (l*s))
    (hv : 0 < v) (hv' : v ≤ 1) (hf : 0 < f) (hf' : f ≤ level β s * Real.sqrt v)
    (hcap : ∀ i, p i ∈ box (3*s) →
      response (ghost G S hh) (Source.table q v) (some i) none ≤ f)
    (hbad : K * mean G q (π ∘ place N w) (box (3*s)) x * f <
      (reach (ghost G S hh) (Source.table q v) (some x) none (target p 0 s)).toReal *
        level β s ^ 2) :
    0 < ((box (3*s)).card:ℝ) * mean G q (π ∘ place N w) (box (3*s)) x := by
  have h₀ : 0 < ((box (3*s)).card:ℝ) := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    positivity
  refine mul_pos h₀ ?_
  have h₁ : 0 ≤ mean G q (π ∘ place N w) (box (3*s)) x :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) h₀.le
  refine lt_of_le_of_ne h₁ fun he => ?_
  have ht := test_finite G (t := s) π S β hl w p hp q hq hQ hc x hx h hh v hv hv' f hf hf' hcap
  have heq : Source.physical (fun i => p i ∈ box s) = target p 0 s := by
    funext i
    cases i <;> simp [Source.physical,target]
  rw [heq] at ht
  have hh' := hbad.trans_le ht
  simp only [← he,mul_zero,zero_mul,lt_self_iff_false] at hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen
