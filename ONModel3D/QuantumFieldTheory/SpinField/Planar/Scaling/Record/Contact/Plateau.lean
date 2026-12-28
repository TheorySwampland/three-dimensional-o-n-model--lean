module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Comparison

/-! On a long charge plateau, a fixed macroscopic radius is enough
to separate all meeting clusters at any later prescribed resolution.
The true free-volume limit is taken before the dyadic scale limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Axis
open IntegerCharge.Growth.History (State)

@[expose] def InteriorMass (ν : State) (V : Annulus) (d : ℝ) : Prop :=
  ∀ j ≥ V.L, ∃ᶠ N in atTop, d ≤ mass ν V j N

/-- The charge weight at each fixed contraction is comparable from
below to the weight at the outer radius, with a uniform constant. -/
@[expose] def Flat (ν : State) (u : ℕ → ℕ) (M : ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, volumeWeight ν (u n) ≤ M * volumeWeight ν (u n-k)

variable {ν : State} {u : ℕ → ℕ} {V : Annulus} {d K M : ℝ}

theorem InteriorMass.cross (hc : InteriorMass ν V d) : Cross ν V d :=
  fun j hj => (hc j hj).mono fun _ h =>
    h.trans (cost_le ν j ⟨1,meeting_one V j⟩ (crossing_le V j))

theorem Flat.subseq (hf : Flat ν u M) {w : ℕ → ℕ} (hw : StrictMono w) :
    Flat ν (u ∘ w) M :=
  fun k => hw.tendsto_atTop.eventually (hf k)

theorem score_bound (hν : IsFreeBoundaryState betaChi ν)
    (hs : Single ν V K) (hu : Tendsto u atTop atTop) (hf : Flat ν u M)
    (l : ℕ) (hl : V.L ≤ l) :
    ∀ᶠ n in atTop, ∀ᶠ N in atTop, score ν V (u n) l N ≤ factor V K * M := by
  filter_upwards [hu.eventually (eventually_ge_atTop l),hf l] with n hn hw
  have he : u n - l + V.L ≤ u n := by omega
  have hp : 0 ≤ factor V K := by unfold factor; positivity
  filter_upwards [hs _ _ he] with N hN
  apply le_of_mul_le_mul_right _ (weight_pos hν (u n-l))
  rw [mul_assoc]
  exact (cost_packing hν he hN).trans (mul_le_mul_of_nonneg_left hw hp)

theorem separate (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d)
    (hc : InteriorMass ν V d) (hs : Single ν V K)
    (hu : Tendsto u atTop atTop) (hf : Flat ν u M) (p : ℕ) :
    ∃ k ≥ p, ∃ w : ℕ → ℕ, StrictMono w ∧
      ∀ l ≥ k+2, ∀ᶠ n in atTop, ∃ᶠ N in atTop, d/2 ≤ apartMass ν V (u (w n)) k l N := by
  have hh : ∀ᶠ n in atTop, ∃ᶠ N in atTop, d ≤ mass ν V (u n) N :=
    (hu.eventually (eventually_ge_atTop V.L)).mono fun n hn => hc (u n) hn
  obtain ⟨k,hk,h⟩ := select hν hd hu hh (m := max p V.L) (D := factor V K * M)
    (fun l hl => score_bound hν hs hu hf l (le_of_max_le_right hl))
  exact ⟨k,le_of_max_le_left hk,h⟩

theorem flat_of_failure (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * Charge.mass ν (2^j) ≤ volumeWeight ν j) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Flat ν u (2*M) := by
  obtain ⟨v,hv,he⟩ := plateau hν h hw
  let t (n : ℕ) := v n + (n+1)
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right ..) hv
  have hf : Flat ν t (2*M) := by
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (he n (t n-k) (by unfold t; omega) (Nat.sub_le ..)).2
  obtain ⟨w,hw,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨t ∘ w,hm,hf.subseq hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
