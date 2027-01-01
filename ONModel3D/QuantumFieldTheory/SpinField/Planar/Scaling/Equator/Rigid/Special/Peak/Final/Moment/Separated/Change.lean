module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Holes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change the masked pair to the truncated core under the original normalization. The terminal increment consists of exactly the two protected predictions and one small field dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}

theorem pair_bounded (h : Holes F z u P) : IsBoundedObservable (pair F z) :=
  h.bounded.mul (h.bounded.translate z)

variable (h : Sparse F j A B C f) (hs : Holes F z u P)
include h hs

theorem charge (hd : Price.Rate D) (hk : A ≤ k) (hw : w ∈ Icc k (2*k)) :
    let e := empty F z u f
    ∃ I : Finset Site, Paid I (F.site (F.removed k j e)) (pair F z * extra F j e k w)
      ((D*P)^2*(C*A)*k^(-5/4:ℝ)) := by
  have he : Sparse F j A B C (empty F z u f) :=
    {h with source := empty_source h.source _ _ _,thin := h.thin.mono (empty_le h.source F z u)}
  obtain ⟨I,hI⟩ := he.guard hd (hs.disjoint h.smooth.1) (hs.blank h.source) hk hw
  rw [Holes.product] at hI
  have ha := zero_lt_one.trans_le h.amp
  have hc := zero_lt_one.trans_le h.cost
  have hp := ha.trans_le hk
  refine ⟨I,hI.mono ?_⟩
  rw [mul_assoc ((D*P)^2)]
  exact mul_le_mul_of_nonneg_right (hs.cost hd.pos.le) (by positivity)

theorem change (hd : Price.Rate D) (hk : A ≤ k) :
    |Source.Expansion.raw F f (F.mask u 0 f F.A * F.mask u z f (shift z F.A)) -
      Source.Expansion.raw F (F.removed k j (empty F z u f)) (pair F z)| ≤
      Center.total * ((D*P)^2*(C*A)*F.mass f*k^(-5/4:ℝ)) := by
  have he := empty_source h.source F z u
  have hm := Frame.mass_mono h.free h.smooth.1 he.toCompactSource h.source.toCompactSource
    he.nonneg (empty_le h.source F z u)
  have ha := zero_lt_one.trans_le h.amp
  have hc := zero_lt_one.trans_le h.cost
  rw [raw_empty h.smooth.1 h.source.toCompactSource hs.radius hs.apart]
  exact tail h.free h.smooth.1 he hm (pair_bounded hs) (h.amp.trans hk)
    (by positivity) (fun _ hu _ hw => charge h hs hd (hk.trans hu) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
