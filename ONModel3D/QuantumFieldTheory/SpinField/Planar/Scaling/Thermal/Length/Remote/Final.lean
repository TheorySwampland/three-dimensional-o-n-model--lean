module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.NoPlateau

/-! One test at large dyadic peaks suffices for the two
susceptibility powers. For each peak only sufficiently large
finite volumes are needed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter

variable {K R : ℝ} {l : ℕ}

def Peaks (K R : ℝ) (l : ℕ) : Prop :=
  ∀ β : Band, ∀ i : ℕ, Weak.Peak β i → R < Weak.quotient β (2^i) →
    ∀ᶠ N in atTop, Uniform (in_band β.property).1.le K N l (2^i)

theorem Peaks.sources (h : Peaks K R l) (D : ℝ) : Source.Tests D K (R+1) l :=
  fun β hb i _ hp hr => (h ⟨β,hb⟩ i hp ((lt_add_of_pos_right R one_pos).trans_le hr)).mono fun _ hu =>
    hu.source

theorem Peaks.ends (h : Peaks K R l) (hl : 1 ≤ l) : Weak.PeakTests K R (4*l) := by
  intro β hb s hs
  have h₀ : ∀ᶠ N in atTop, ∀ i ≤ s, Weak.Peak β i → R < Weak.quotient β (2^i) →
      Uniform (in_band hb).1.le K N l (2^i) := by
    refine (eventually_all_finite (Set.finite_Iic s)).mpr fun i _ => ?_
    by_cases hi : Weak.Peak β i ∧ R < Weak.quotient β (2^i)
    · exact (h ⟨β,hb⟩ i hi.1 hi.2).mono fun _ hu _ _ => hu
    · exact Eventually.of_forall fun _ hp hi' => (hi ⟨hp,hi'⟩).elim
  filter_upwards [eventually_ge_atTop (44*s),h₀] with N hN hp
  have hx (i : ℕ) (hi : 4*l*2^i ≤ s) : i ≤ s :=
    (Nat.lt_two_pow_self (n := i)).le.trans ((Nat.le_mul_of_pos_left (2^i) (show 0 < 4*l by omega)).trans hi)
  refine ⟨fun i hi hi' hu => ?_,fun x hmem i hi hi' hu => ?_⟩
  · exact (hp i (hx i hi) hi' hu).merged_trial hs (by rwa [mul_assoc] at hi) hN
  · exact (hp i (hx i hi) hi' hu).ordinary_trial hs (by rwa [mul_assoc] at hi) hN x hmem

theorem Peaks.growth (h : Peaks K R l) (ht : Current.BoundedTwist) (hl : 4 ≤ l)
    (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ η > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), Reheat.Growth η c C := by
  obtain ⟨hw⟩ := (h.ends (by omega)).input hK hR ht
  obtain ⟨c,hc,hd⟩ := hw.density 1
  obtain ⟨U,hU,hu⟩ := (h.sources 1).roots hl
  obtain ⟨hm⟩ := hu.meeting ht hd hc hl hU.le
  exact hm.growth ht hw (noPlateau hw hm (hw.windowGap ht))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
