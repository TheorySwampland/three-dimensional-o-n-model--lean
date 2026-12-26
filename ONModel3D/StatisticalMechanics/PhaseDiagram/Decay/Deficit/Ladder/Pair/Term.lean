module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Insert
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Restrict

/-! The scalar entries needed by the weighted insertions of positive/insert.md. Every term
is written with the new slots on the left. The right-side terms act on the transposed block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series MeasureTheory
open Report (Record)

namespace Pair

open Walk (Entry)

variable {V : Type} {F G : Form V} {d k : ℕ}

/-- One insertion of degree `d`. -/
def single (d : ℕ) (F G : Form V) := value (piece true d F * G)

/-- Two insertions of the same low degree. -/
def twin (d : ℕ) (F G : Form V) := value (piece true d F * piece true d F * G)

/-- The three single insertions on one side. -/
def singles (F G : Form V) (a b : Entry V) :=
  single 1 F G a b + single 2 F G a b + single 3 F G a b

theorem single_short (F G : Form V) (a b : Entry V) (h : a.1 < d) : single d F G a b = 0 :=
  (left_piece d F).short G a b h

theorem twin_short (F G : Form V) (a b : Entry V) (h : a.1 < d+d) : twin d F G a b = 0 :=
  ((left_piece d F).mul (left_piece d F)).short G a b h

theorem single_eq (hF : Natural F) (hG : Natural G) (x : Fin (d+k) → V) (b : Entry V) :
    single d F G ⟨d+k,x⟩ b =
      ∑ S : Insert.Pick d k, atom d F (S.split x).1 * value G ⟨k,(S.split x).2⟩ b := by
  rw [single, insert_left (hF.piece _ _) hG (left_piece _ _)]
  simp only [atom_piece]

theorem twin_eq (hF : Natural F) (hG : Natural G) (x : Fin (d+d+k) → V) (b : Entry V) :
    twin d F G ⟨d+d+k,x⟩ b =
      ∑ S : Insert.Pick (d+d) k, (∑ P : Insert.Pick d d,
        atom d F (P.split (S.split x).1).1 * atom d F (P.split (S.split x).1).2) *
          value G ⟨k,(S.split x).2⟩ b := by
  have h := hF.piece true d
  rw [twin, insert_left (h.mul h) hG ((left_piece _ _).mul (left_piece _ _))]
  simp only [atom_product h h (left_piece d F), atom_piece]

theorem right_single (d : ℕ) (F G : Form V) (a b : Entry V) :
    (grade false d (F a b) * G a b) univ = single d (turn F) (turn G) b a := by
  have h := value_turn (piece false d F * G) b a
  rw [turn_mul, turn_piece] at h
  exact h.symm

theorem right_twin (d : ℕ) (F G : Form V) (a b : Entry V) :
    (grade false d (F a b) * grade false d (F a b) * G a b) univ = twin d (turn F) (turn G) b a := by
  have h := value_turn (piece false d F * piece false d F * G) b a
  rw [turn_mul, turn_mul, turn_piece] at h
  exact h.symm

theorem low_single (F G : Form V) (a b : Entry V) :
    (low true (F a b) * G a b) univ = singles F G a b := by
  rw [low, add_mul, add_mul, Series.add_apply, Series.add_apply]
  rfl

theorem low_right (F G : Form V) (a b : Entry V) :
    (low false (F a b) * G a b) univ = singles (turn F) (turn G) b a := by
  rw [low, add_mul, add_mul, Series.add_apply, Series.add_apply, right_single, right_single, right_single]
  rfl

end Pair

namespace Walk

open Pair

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K)

/-- The coefficient of one homogeneous insertion is the low-order reply in the stopped path. -/
theorem atom_responses (r : Ω → ℝ) {d : ℕ} (x : Fin d → V) :
    atom d (T.responses Q k ξ r) x = Low.reply (T.mean k.val ξ) r (fun i => Q (x i)) := by
  have h : univ.map (Function.Embedding.inl : Fin d ↪ Fin d ⊕ Fin 0) = univ := by
    ext i
    rcases i with i | i
    · simp
    · exact i.elim0
  have h1 := Low.reply_sub (Function.Embedding.inl : Fin d ↪ Fin d ⊕ Fin 0) (T.mean k.val ξ) r
    (slots Q ⟨d,x⟩ ⟨0,Fin.elim0⟩)
  rw [h] at h1
  exact h1

theorem atom_reports {d : ℕ} (x : Fin d → V) :
    atom d (T.reports Q k ξ) x = Low.replyAt T Q k ξ x := T.atom_responses Q k ξ _ _

/-- The drift from the correction on the left. -/
def leftFlux (a b : Entry V) : ℝ :=
  singles (T.reports Q k ξ) (T.shiftHeat Q k ξ true) a b +
  (1/2) * twin 2 (T.reports Q k ξ) (T.pairSeries Q k ξ) a b -
  (1/2) * twin 3 (T.reports Q k ξ) (T.pairSeries Q k ξ) a b

theorem leftFlux_eq (a b : Entry V) :
    sideFlux true (T.reports Q k ξ a b) (T.pairSeries Q k ξ a b) (T.heatSeries Q k ξ a b) univ =
      T.leftFlux Q k ξ a b := by
  rw [sideFlux_eq, Series.sub_apply, Series.add_apply, Series.add_apply, Series.add_apply,
    const_mul_apply, const_mul_apply]
  rfl

theorem rightFlux_eq (a b : Entry V) :
    sideFlux false (T.reports Q k ξ a b) (T.pairSeries Q k ξ a b) (T.heatSeries Q k ξ a b) univ =
      T.leftFlux Q k ξ b a := by
  have h : shifted false (T.reports Q k ξ a b) (T.pairSeries Q k ξ a b) (T.heatSeries Q k ξ a b) =
      T.shiftHeat Q k ξ false a b := rfl
  rw [sideFlux_eq, h, Series.sub_apply, Series.add_apply, Series.add_apply, Series.add_apply,
    const_mul_apply, const_mul_apply, right_single, right_single, right_single, right_twin, right_twin,
    turn_reports, turn_shiftHeat, turn_pair]
  rfl

theorem fluxTable_eq {k : Fin K} {ξ : Record K} (hm : T.mass k.val ξ ≠ 0) (a b : Entry V) :
    T.fluxTable Q k ξ a b = T.leftFlux Q k ξ a b + T.leftFlux Q k ξ b a +
      singles (T.reports Q k ξ) (T.otherHeat Q k ξ) a b := by
  change flux Table.Partition.Pure (T.reports Q k ξ a b) _ _ univ = _
  rw [flux_eq (T.reports_empty Q hm a b), Series.add_apply, Series.add_apply, leftFlux_eq, rightFlux_eq]
  exact congrArg (_ + ·) (low_single (T.reports Q k ξ) (T.otherHeat Q k ξ) a b)

/-- The low part of the noise. Only the first two orders of the extra reply, the third order of
the report reply on the left, and the full report reply on the right enter this expression. -/
theorem lowerTable_eq (hQ : ∀ x, Tame μ (Q x)) (v : Ω → ℝ) (a b : Entry V) :
    T.lowerTable Q k ξ v a b =
      T.mean k.val ξ v * T.pairTable Q k.val ξ a b +
      (single 1 (T.responses Q k ξ v) (T.pairSeries Q k ξ) a b +
        single 2 (T.responses Q k ξ v) (T.pairSeries Q k ξ) a b +
        single 3 (T.reports Q k ξ) (T.pairSeries Q k ξ) a b +
        singles (T.reports Q k ξ) (T.pairSeries Q k ξ) b a) := by
  change (adjustment (T.mean k.val ξ v) (T.reports Q k ξ a b) (T.responses Q k ξ v a b) *
    T.pairSeries Q k ξ a b) univ = _
  rw [adjustment, add_mul, add_mul, add_mul, add_mul, Series.add_apply, Series.add_apply,
    Series.add_apply, Series.add_apply, const_mul_apply, pairSeries_univ _ _ _ _ _ hQ, low_right,
    turn_reports, turn_pair]
  rfl

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
