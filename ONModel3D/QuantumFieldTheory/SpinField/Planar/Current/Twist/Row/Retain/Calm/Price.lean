module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Source
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Plain

/-!
# Finite comparison data and the two tuple estimates

All source words used at scale v have bounded length on the panel.
The incoming index can be outside the panel. In the inequality with
pads each pad must still belong to the panel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Adaptive (Record lapse tupleCost weakPrice padUnit)
open Relative.Probe (frame)
open Relative.Weak (Spaced)
open Threshold (axial)
open Qualification (amplitude)
open scoped ENNReal

structure Comparable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival) (v : ℕ) :
    Prop where
  pair : ∀ {r : S.I → ℝ}, r ≤ S.q → ∀ x ∈ frame S.o v, ∀ y ∈ frame S.o v,
    (state S r).pair x y ≤ 2 * twoPoint ν (x-y)
  visit : ∀ {r : S.I → ℝ}, r ≤ S.q → ∀ x ∈ frame S.o v, ∀ u ∈ frame S.o v, ∀ w ∈ frame S.o v,
    (state S r).visit x u w ≤ 2 * fourPoint ν x x u w
  source : ∀ {r : S.I → ℝ}, r ≤ S.q → ∀ X Y : List Site, X.length + Y.length ≤ v →
    X.length = Y.length + 1 → (∀ z ∈ X++Y, z ∈ frame S.o v) →
    ∀ u ∈ frame S.o v, ∀ w ∈ frame S.o v,
      (state S r).read (Relative.Weak.source X Y u w) ≤ 2 * Dipole.corr ν (Relative.Weak.source X Y u w)

def grain (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (v : ℕ) : ℝ :=
  ((Weak.grain hν hp hp').choose_spec.choose_spec.2.2.2 (5+v)).choose

structure Fit (ν : ProbabilityMeasure (SpinConfiguration 2)) (p A : ℝ) (M : ℕ) (S : Arrival) (v : ℕ) :
    Prop where
  ready : S.Ready M v
  indexed : Indexed S
  bounds : S.Bounds ν v
  compare : Comparable ν S v
  record : Record ν p A v
  three : 3 ≤ v
  power : ∀ (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3),
    Local.Interior ν S v (Local.allowance hν hp hp' v)
  small : ∀ (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3),
    Local.Interior ν S v (grain ν p hν hp hp' v)
  safe : ∃ δ > (0:ℝ), Weak.Interior ν (state S S.q) (frame S.o v) δ ∧
    ∀ m ≤ v, ∀ r ≤ 2^v, Weak.Safe ν m r (72 * amplitude ν (r/4)) δ

def Priced (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m D : ℕ) (C : ℝ)
    (S : Arrival) (v : ℕ) (Pool : Set S.I) (t : S.I) (ℓ j : ℕ) (x : ℝ) : Prop :=
  ∀ {r : S.I → ℝ} {w : List S.I} {u : S.I} {f : Site → Site}, 0 ≤ r → r ≤ S.q → w.length = m →
    (∀ z ∈ w, z ∈ Pool) → Spaced (w.map S.loc) (S.loc t) (D*ℓ) ℓ →
    (∀ z ∈ w, f (S.loc z) ∈ frame S.o v ∧ ‖f (S.loc z) - S.loc z‖ = (2:ℝ)^j) →
    (∀ z ∈ w, axial ν (2^j) / 4 ≤ (state S r).pair (S.loc z) (f (S.loc z))) →
    ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law S.graph r u t ≤
      x * (4^m / axial ν (2^j) * tupleCost ν ρ m ℓ j C) *
        weakPrice (state S r) f (w.map S.loc) (S.loc u) (Real.sqrt (r u)) (padUnit ν ρ j C)

def Paired (ν : ProbabilityMeasure (SpinConfiguration 2)) (m D : ℕ) (C : ℝ)
    (S : Arrival) (Pool : Set S.I) (t : S.I) (l : ℕ) (x : ℝ) : Prop :=
  ∀ {r : S.I → ℝ} {w : List S.I} {u : S.I}, 0 ≤ r → r ≤ S.q → w.length = m →
    (∀ z ∈ w, z ∈ Pool) → Spaced (w.map S.loc) (S.loc t) (D*l) l →
    ∫ h, (w.map fun x => lapse r x h).prod ∂Marked.law S.graph r u t ≤
      x * (C * (72 * amplitude ν (l/4))^(m-1) * axial ν l) *
        (w.map fun x => response S.graph r u x).sum

open Long.Cone.State (place)
open Relative.Probe (frame_mem)
open Bridge.Prediction (region mem_region)
open Critical (mem_box_norm)
open Adaptive (axisStep axisStep_norm)
open Arrival

variable {ρ : ℝ} {S : Arrival} {v j : ℕ}

/-- The sites in the ball of radius ρ. -/
def ball (S : Arrival) (v : ℕ) (ρ : ℝ) : Finset S.I :=
  Finset.univ.filter fun y => ‖place v S.o (S.loc y)‖ ≤ ρ

theorem mem_ball {S : Arrival} {v : ℕ} {y : S.I} : y ∈ ball S v ρ ↔ ‖place v S.o (S.loc y)‖ ≤ ρ := by
  simp [ball]

theorem ball_panel (hρ : ρ < 16) (S : Arrival) (v : ℕ) : ball S v ρ ⊆ S.panel v :=
  fun _ hy => place_panel hρ (mem_ball.mp hy)

/-- The region of radius twice the ring scale around a site of the ball lies in the frame. -/
theorem ball_region (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : S.I} (hx : x ∈ ball S v ρ) :
    region (S.loc x) (2*2^j) ⊆ frame S.o v := by
  intro z hz
  rw [frame_mem]
  intro k
  have hp : (0:ℝ) < 2^v := by positivity
  have h₁ : |(((S.loc x) k - S.o k : ℤ):ℝ)| ≤ ρ*2^v := by
    have h := (PiLp.norm_apply_le (place v S.o (S.loc x)) k).trans (mem_ball.mp hx)
    have he : place v S.o (S.loc x) k = (((S.loc x) k - S.o k : ℤ):ℝ)/(2:ℝ)^v := by
      rw [Long.Cone.State.Arrival.place_flat]
      rfl
    rwa [he,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
  have h₂ : |((z k - (S.loc x) k : ℤ):ℝ)| ≤ 2*(2:ℝ)^j := by
    have := (norm_le_pi_norm (z - (S.loc x)) k).trans (mem_box_norm.mp (mem_region.mp hz))
    rw [Pi.sub_apply,Int.norm_eq_abs] at this
    exact this.trans_eq (by push_cast; ring)
  have h₃ : |((z k - S.o k : ℤ):ℝ)| < 16*2^v := by
    have : ((z k - S.o k : ℤ):ℝ) = ((z k - (S.loc x) k : ℤ):ℝ) + (((S.loc x) k - S.o k : ℤ):ℝ) := by push_cast; ring
    rw [this]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [h₁,h₂,hin]
  have h₄ := abs_lt.mp h₃
  constructor
  · exact_mod_cast h₄.1.le
  · exact_mod_cast h₄.2

theorem near_frame (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : S.I} (hx : x ∈ ball S v ρ) {z : Site}
    (hz : ‖z - (S.loc x)‖ ≤ 2*(2:ℝ)^j) : z ∈ frame S.o v :=
  ball_region hin hx (mem_region.mpr (mem_box_norm.mpr (hz.trans_eq (by push_cast; ring))))

theorem ring_panel (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : S.I} (hx : x ∈ ball S v ρ) :
    ring S j x ⊆ S.panel v := fun _ hz =>
  mem_panel.mpr (near_frame hin hx (mem_ring.mp hz).2)

theorem axis_frame (hin : 2*(2:ℝ)^j < (16-ρ)*2^v) {x : S.I} (hx : x ∈ ball S v ρ) :
    (S.loc x) + axisStep j ∈ frame S.o v ∧ (S.loc x) - axisStep j ∈ frame S.o v := by
  have hp : (0:ℝ) < 2^j := by positivity
  refine ⟨near_frame hin hx ?_,near_frame hin hx ?_⟩
  · rw [add_sub_cancel_left,axisStep_norm]; linarith
  · rw [sub_sub_cancel_left,norm_neg,axisStep_norm]; linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
