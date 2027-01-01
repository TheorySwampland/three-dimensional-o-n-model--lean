module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Residual

/-! The vacuum partition factors on regions which do not touch. The split is intrinsic on every smaller subset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

theorem disjoint (h : (lattice H).Apart X Y) : Disjoint X Y :=
  disjoint_left.mpr fun i hi hj => h i hi i hj ((lattice H).self _)

theorem split_sub {P : Finset Site} (hp : P ∈ Translation.Reversal.split H X) : P ⊆ X := by
  intro i hi
  rw [← support_split H X]
  exact mem_support.mpr ⟨P,hp,hi⟩

theorem split_disjoint (hH : 0 ≤ H) (h : (lattice H).Apart X Y) :
    Disjoint (Translation.Reversal.split H X) (Translation.Reversal.split H Y) := by
  refine disjoint_left.mpr fun P hp hq => ?_
  obtain ⟨i,hi⟩ := ((split_packet hH X).connected _ hp).1
  exact disjoint_left.mp (disjoint h) (split_sub hp hi) (split_sub hq hi)

theorem split_union (hH : 0 ≤ H) (h : (lattice H).Apart X Y) :
    Translation.Reversal.split H (X ∪ Y) =
      Translation.Reversal.split H X ∪ Translation.Reversal.split H Y := by
  have hx := split_packet hH X
  have hy := split_packet hH Y
  have hu : Acceleration.Register.Packet H
      (Translation.Reversal.split H X ∪ Translation.Reversal.split H Y) := by
    constructor
    · exact fun P hp => (mem_union.mp hp).elim (hx.connected P) (hy.connected P)
    intro P hp Q hq hn i hi j hj
    rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
    · exact hx.apart P hp Q hq hn i hi j hj
    · exact (apart_iff hH).mp h i (split_sub hp hi) j (split_sub hq hj)
    · exact (apart_iff hH).mp h.flip i (split_sub hp hi) j (split_sub hq hj)
    exact hy.apart P hp Q hq hn i hi j hj
  have he := split_support hu
  have hs (D V : Finset (Finset Site)) : support (D ∪ V) = support D ∪ support V := by
    ext i
    simp [support,or_and_right,exists_or]
  rw [hs,support_split,support_split] at he
  exact he

theorem multiplicative (hH : 0 ≤ H) (h : (lattice H).Apart X Y) (z : Reading) :
    Multiplicative (gas H z) X Y := by
  intro P hp Q hq
  unfold gas Translation.Reversal.scalars
  rw [split_union hH (h.restrict hp hq),prod_union (split_disjoint hH (h.restrict hp hq))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
