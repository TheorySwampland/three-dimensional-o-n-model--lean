module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Enclosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An arbitrary enclosed error can be coupled to the distant mask at
the enlarged physical unit. No pointwise control on the error is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

theorem mean (h : Unit.Large F z f Y M B R P C) (hν : IsFreeBoundaryState betaChi F.ν)
    (hx : Enclosed F B z R f X V) (ho : Outer.Estimate F.ν p K W)
    (ht : W ≤ exp F.t) (hr : W ≤ R/B) :
    |F.mean f (X * F.mask (hole R) z f (shift z Y))| ≤ K*V*C*P*(R/B)^(-p) := by
  have hb := zero_lt_one.trans_le h.unit
  have hs : (frame F B).ρ ∈ Ioc (0:ℝ) (1/10^10) :=
    ⟨div_pos h.smooth.1 hb,(div_le_self h.smooth.1.le h.unit).trans h.smooth.2⟩
  have hi : W ≤ exp (frame F B).t := by
    rw [Unit.time hb]
    exact ht.trans (le_mul_of_one_le_right (exp_pos _).le h.unit)
  have he := ho (F := frame F B) rfl hs hi z
  rw [Unit.distance hb,h.distance] at he
  have hv : Light B 1 f := fun s h₁ y hy => (h.sparse s h₁ y hy).trans_eq (one_mul _).symm
  have hw := he hr (scaled h hν hx ⟨one_pos,le_rfl⟩ hv le_rfl).toWindow
  change |Source.Expansion.raw (frame F B) (field (frame F B) (R/B) z (pull F B f))
    (X*shift z Y)| ≤ _ at hw
  rw [Unit.outer hb,Unit.raw hb] at hw
  have hm := zero_lt_one.trans_le (Frame.mass_one hν h.smooth.1
    h.positive.toCompactSource h.positive.nonneg)
  change |Source.Expansion.raw F f _ / F.mass f| ≤ _
  rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_comm X,
    Source.Expansion.remove_left h.smooth.1 h.positive.toCompactSource,mul_comm _ X]
  exact hw.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
