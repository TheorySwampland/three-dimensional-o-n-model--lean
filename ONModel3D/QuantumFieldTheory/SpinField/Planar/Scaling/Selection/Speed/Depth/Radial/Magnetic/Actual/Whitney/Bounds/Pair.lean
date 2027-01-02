module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Slow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single clipped extensive energy or central sum approximates the corresponding perturbations in the two input laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Scope (Panel pay)
open Meet (PositiveScale)
open Meet.Taylor (slow_add slow_const slow_pow)
open Meet.Green (Slow)

variable {I : Type} {l : Filter I} {y : I → ℝ} {S : I → ℕ} {a b : ℕ}

open Chain.Scale.Report.Gain.Carrier (sharpen)
open Update (central)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : I → Letters A} {hp : ∀ i L x, 0 < entries (p i) L x}
    {hq : ∀ i L x, 0 < entries (q i) L x}

def Near (l : Filter I) (y : I → ℝ) (p q : I → Letters A) : Prop :=
  ∀ j ≥ (2:ℕ), ∃ a : ℕ, ∀ᶠ i in l, Chain.Scale.Report.distance j a (p i) (q i) ≤ y i

def Covers {p q : Letters A} (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (k : ℕ) (y : ℝ) (d : ℕ) (F G : Word A n → ℝ) : Prop :=
  ∃ f : Word A n → ℝ, (∀ x, |f x| ≤ y) ∧
    Moment (table p hp (box n)) k (y^d) (F-f) ∧
    Moment (table q hq (box n)) k (y^d) (G-f)

def need (d k : ℕ) := 2*((d+2)*k)

theorem pair (hy : PositiveScale l y) (hs : Panel l y S)
    (hp : ∀ i L x, 0 < entries (p i) L x) (hq : ∀ i L x, 0 < entries (q i) L x)
    (hne : Near l y p q) (m d k : ℕ) (hk : 2 ≤ k) (hδ : 0 < δ) :
    ∀ᶠ i in l, Homogeneous (p i) → Homogeneous (q i) →
      ∀ H : Layers A, Decays (p i) (need d k) δ (y i^5) H →
      Covers (hp i) (hq i) k (y i) d (central m (S i) H)
        (central m (S i) (sharpen (p i) (q i) H)) ∧
      Covers (hp i) (hq i) k (y i) d (energy H (combine (S i) m))
        (energy (sharpen (p i) (q i) H) (combine (S i) m)) := by
  have hk' : k ≤ (d+2)*k := Nat.le_mul_of_pos_left _ (by omega)
  have ht : k ≤ (d+1)*k := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨a,ha⟩ := hne ((d+1)*k) (hk.trans ht)
  obtain ⟨b,hb⟩ := hne (need d k) (hk.trans (hk'.trans (Nat.le_mul_of_pos_left _ two_pos)))
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,ha,hb,lost_price hy hs m a d,
    sharp_price hy hs m b d k,small_energy hy (hs.combined hy m) (by decide : 2 < 5),
    small_center hy hs m,pay hy (slow_const hy 6) (Nat.lt_succ_self d)]
    with i hi hu h₁ h₂ h₃ h₄ h₅ h₆ h₇ hP hQ H hH
  have hb' := both (hp i) (hq i) hP hQ hδ
    (hH.mono (Nat.mul_le_mul_left 2 hk') le_rfl (pow_le_one₀ hi.le hu))
    (by omega) (by omega : 0 < d+2) h₂ m (S i)
  have ht' := hH.mono (show (d+1+1)*k ≤ need d k from Nat.le_mul_of_pos_left _ two_pos)
    le_rfl le_rfl
  have hc (F G : Word A (combine (S i) m) → ℝ)
      (hf : Moment (table (p i) (hp i) (box (combine (S i) m))) ((d+1+1)*k) (y i^2) F)
      (he : Moment (table (q i) (hq i) (box (combine (S i) m))) k (y i^(d+1))
        (Dual.gate (p i) (q i) _ F-G)) :
      Covers (hp i) (hq i) k (y i) d F G := by
    obtain ⟨hp',hq'⟩ := clip_error (hp i) (hq i) (by omega) (Nat.succ_pos d) hi hu h₁ h₃ hf he
    exact ⟨clip (p i) (q i) (y i) F,cap _ _ hi.le _,hp'.mono
      ((mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 6) (by positivity)).trans h₇),
      hq'.mono h₇⟩
  exact ⟨hc _ _ ((central_price (hp i) hP (lt_of_lt_of_le (by decide : (0:ℕ) < 2) (hk.trans hk')) hδ ht' m (S i)).mono h₆)
    (hb'.1.mono h₄),hc _ _ ((energy_price (hp i) hP (hk.trans hk') hδ (by positivity) ht'
      (combine (S i) m)).mono h₅) (hb'.2.mono h₄)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end
