module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.CommonHit.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

/-! The critical twist and the ordinary root bound supply a separated
macroscopic contact. Only after choosing its margins do we choose a
large enough inner window for the split and interior estimates. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter Critical
open NonGaussian (betaChi)
open Newton.Contact (Roots)

variable {D K H : ℝ} {L W : ℕ}

/-- Arbitrarily large fixed factors suffice for the averaging radius.
The constants and the dyadic separation may depend on the margins. -/
def ArmSplit (D : ℝ) : Prop :=
  ∀ a A : ℝ, 0 < a → ∃ᶠ B : ℕ in atTop, ∃ (J : ℕ) (U : ℝ), 0 < U ∧
    ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i + J ≤ j → (2:ℝ)^j * m β ≤ D →
      ∀ z, ∀ e ∈ ends a A j z, splitPair β (B*2^i) z e * relative β i ≤
        U * g β j ^ 2 * relative β j

theorem ArmSplit.linear_of_density (hs : ArmSplit D) (ht : Current.BoundedTwist)
    {c : ℝ} (hd : Density D c) (hc : 0 < c) (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) :
    Nonempty (Linear.Input D) := by
  obtain ⟨C,J,a,A,M,ha,hM,hm⟩ := Newton.Contact.contact ht hd hc hL hK hr
  obtain ⟨B,⟨j,U,hU,hu⟩,hB'⟩ := ((hs a A ha).and_eventually
    (eventually_ge_atTop (L+8))).exists
  obtain ⟨d,hp,hi⟩ := hd.interior_at hc (show 1 ≤ B by omega)
  let T := max K (max M U)
  have h₁ : K ≤ T := le_max_left ..
  have h₂ : M ≤ T := le_trans (le_max_left ..) (le_max_right ..)
  have h₃ : U ≤ T := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨⟨L,B,C,max J j,a,A,T,d,hL,hB',ha,hM.trans_le h₂,hp,?_,?_,hi,?_⟩⟩
  · intro β hb k hk h
    refine (hm β hb k (by omega) h).frequently.mono fun N hn => ?_
    exact hn.trans (mul_le_mul_of_nonneg_right h₂ (Record.Contact.mean_nonneg ..))
  · intro β hb i h
    exact (hr β hb i h).mono fun N hn => Linear.Root.mono hn h₁
  · intro β hb i k hik h z e he
    exact (hu β hb i k (by omega) h z e he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) (relative_pos (in_band hb).1 _).le)

theorem ArmSplit.linear (hs : ArmSplit D) (ht : Current.BoundedTwist)
    (hw : Wire.Input) (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) :
    Nonempty (Linear.Input D) := by
  obtain ⟨c,hc,hd⟩ := hw.density D
  exact hs.linear_of_density ht hd hc hL hK hr

theorem ArmSplit.meeting_of_density (hs : ArmSplit D) (ht : Current.BoundedTwist)
    {c : ℝ} (hd : Density D c) (hc : 0 < c) (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) :
    Nonempty (Meeting D) := by
  obtain ⟨h⟩ := hs.linear_of_density ht hd hc hL hK hr
  obtain ⟨ha⟩ := h.arrival
  exact ha.meeting hd hc

theorem ArmSplit.meeting (hs : ArmSplit D) (ht : Current.BoundedTwist)
    (hw : Wire.Input) (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) :
    Nonempty (Meeting D) := by
  obtain ⟨h⟩ := hs.linear ht hw hL hK hr
  exact h.meeting hw

theorem Meeting.growth (h : Meeting 1) (ht : Current.BoundedTwist)
    (hw : Wire.Input) (hp : NoPlateau) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C := by
  obtain ⟨M,hM,hcomp⟩ := hw.comparison h
  exact growth_of_twist hw h hM hcomp hp ht

theorem ArmSplit.growth (hs : ArmSplit 1) (ht : Current.BoundedTwist)
    (hw : Wire.Input) (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots 1 K L) (hp : NoPlateau) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C := by
  obtain ⟨h⟩ := hs.meeting ht hw hL hK hr
  exact h.growth ht hw hp

theorem growth_of_tests (ht : Current.BoundedTwist) (hw : Weak.Tests H W) (hH : 0 ≤ H)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots 1 K L) (hs : ArmSplit 1) (hp : NoPlateau) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), Reheat.Growth η c C := by
  obtain ⟨hi⟩ := hw.input hH ht
  exact hs.growth ht hi hL hK hr hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
