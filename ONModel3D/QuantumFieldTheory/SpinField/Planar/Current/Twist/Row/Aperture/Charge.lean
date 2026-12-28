module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Suffix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Uniform

/-! Transfer an ordinary price and an ordinary growth exponent to
the two-charge problem. The two marked tests need only be checked
on flat sequences converging to contact. Both the clock and the
one-sided comparison are established before choosing a sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture

open Filter NonGaussian
open Scaling.Thermal.Length.Newton.Contact (Roots)
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Record.Contact (Annulus Bounds TimeBound Concentrated Flat Late Saving)

variable {ν : State} {p A K M P : ℝ} {l B : ℕ}

/-- The endpoint deficit on a flat sequence is a consequence of
the weight comparison. No deficit assumption is needed. -/
theorem bounds_of_weights (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K)
    (hM : 0 < M) (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j)
    (ht : ∀ V : Annulus, 20 ≤ V.a * 2^V.L →
      ∀ u H, 0 < H → Flat ν u H → Concentrated ν u → Late ν V u ∧ Saving ν V u) :
    Bounds ν := by
  refine Subsequence.bounds hν (by linarith only [hp]) hA hg hB hK hh hM hw ?_ ht
  intro u H hH hf hc
  obtain ⟨ε,hε,he⟩ := Subsequence.suffix_gap hν hp hA hg hM hw
    hc.increasing.tendsto_atTop hH hf
  exact ⟨ε,hε,(he 0).mono fun n hn => hn (u n) (Nat.sub_le ..) le_rfl⟩

/-- The periodic price supplies the free-graph clock on an
elevenfold box and gives uniform charge comparisons at every scale. -/
theorem weights_of_price (hν : IsFreeBoundaryState betaChi ν)
    (hl : 4 ≤ l) (hP : ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ P)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R) :
    ∃ D K M : ℝ, 0 < D ∧ Roots 0 D l ∧ 0 < K ∧ TimeBound ν 11 K ∧ 0 < M ∧
      ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j := by
  obtain ⟨D,hD,hr⟩ := Free.roots hl hP
  obtain ⟨C,hC,hh⟩ := Time.time_bound hν hl hD.le hr (by linarith only [hp]) hA hg
  obtain ⟨L,hL,hw⟩ := Subsequence.uniform hν hp hA hg (by decide : 10 ≤ 11) hC hh
  exact ⟨D,C,L,hD,hr,hC,hh,hL,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
