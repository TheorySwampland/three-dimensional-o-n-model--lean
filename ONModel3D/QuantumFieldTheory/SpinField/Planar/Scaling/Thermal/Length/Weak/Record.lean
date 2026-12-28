module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Field

/-! The two weak ends from single-root estimates only at the
dyadic maxima of the susceptibility divided by the scale. The
threshold for this quotient is arbitrary, fixed throughout the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical Filter NonGaussian NonGaussian.Bridge Arrival

variable {K M : ℝ} {L : ℕ}

theorem trial_of_field {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {g : Bridge.Graph V E} {p : V → Site} {P : Site → V} {x : V} {S : Finset V}
    {β : ℝ} {s r : ℕ}
    (h : ∀ z ∈ zone s r, Source.Field g 1 x S
      (fun y => p y-z ∈ box r) (fun y => p y-z ∈ box (3*r)) (level β r)
      (K * (row g P x z (3*r) / (box (3*r)).card))) :
    Trial g p P x S β K s r := by
  intro z hz t ht f hf hu hm
  have he : target p z r = Source.physical (fun y => p y-z ∈ box r) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact (h z hz).one t ht f hf hu hm

def PeakTests (K M : ℝ) (L : ℕ) : Prop :=
  ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ s : ℕ, 1 ≤ s →
    ∀ᶠ N in atTop,
      OnPeak (mergedGraph (in_band hb).1.le s N) (mergedPos s N) (sample N) none
        ((left s N).image some) β K M L s ∧
      ∀ x : ↥(box N), x.val ∈ box (10*s) →
        OnPeak (freeGraph (in_band hb).1.le (box N)) (offset s N) (place N (Wire.center s)) x
          (right s N) β K M L s

theorem PeakTests.input (h : PeakTests K M L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ht : Current.BoundedTwist) : Nonempty Wire.Input := by
  obtain ⟨H,hH,ha⟩ := arms ht
  have hH' : 0 < H := one_pos.trans_le hH
  obtain ⟨m,hm⟩ := exists_nat_gt (H^2 * slidingConstant)
  let l := max (max L 16) m
  have hl : 16 ≤ l := (le_max_right _ _).trans (le_max_left _ _)
  have hL : L ≤ l := (le_max_left _ _).trans (le_max_left _ _)
  have hc : H^2 * slidingConstant ≤ l := hm.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨c,hc',hp⟩ := Wire.pole_unconditional
  refine ⟨⟨c,bound H K M l,hc',bound_pos _ _ _ _,
    fun β hb s hs => (hp β hb s hs).frequently,?_,?_⟩⟩
  · intro β hb s hs
    filter_upwards [h β hb s hs,room s] with N hN hr
    exact merged_peak (in_band hb) hs hH' hK hM hl hc hr.1 (ha β (in_band hb) s hs N).2
      (hN.1.weaken hL)
  · intro β hb s hs
    filter_upwards [h β hb s hs,room s] with N hN hr
    exact ordinary_peak (in_band hb) hs hH' hK hM hl hc hr.1 hr.2 (ha β (in_band hb) s hs N).1
      (fun x hx => (hN.2 x hx).weaken hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
