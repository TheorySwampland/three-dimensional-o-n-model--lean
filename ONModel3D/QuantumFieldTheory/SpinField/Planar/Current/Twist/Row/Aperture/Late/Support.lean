module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Hit

/-! The support of an iterated primitive records the entire set of visited
sites. A terminal neighborhood test can therefore be bounded by an ordinary
hit with the original pair of endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

variable {I : Type} [DecidableEq I] {q : I → ℝ} {F G : Reading I}

/-- Exactly the sites in the word have strictly decreased radius. -/
theorem supported (v : List I) (hq : 0 ≤ q)
    (h : ∀ s, 0 ≤ s → s ≤ q → (∀ x, s x < q x ↔ x ∈ v) → F s ≤ G s) :
    integrate v F q ≤ integrate v G q := by
  induction v generalizing q with
  | nil => exact h q hq le_rfl (by simp)
  | cons x v ih =>
    simp only [integrate,primitive]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht =>
      ih (Sector.update_nonneg hq x ht.1.le) fun s hs hs' hm =>
        h s hs (hs'.trans (Sector.update_le _ _ ht.2.le)) ?_
    intro y
    by_cases hy : y=x
    · subst y
      have hle := hs' x
      rw [Function.update_self] at hle
      simp only [hle.trans_lt ht.2,List.mem_cons_self]
    simpa only [Function.update_of_ne hy,List.mem_cons,hy,false_or] using hm y

variable {N i j : ℕ} {V : Annulus}

def tube (V : Annulus) (i j : ℕ) (s : ↥(box N) → ℝ) : Set ↥(box N) :=
  {y | y.val ∈ Contact.region V j ∧ ∃ z : ↥(box N), z.val - y.val ∈ box (2^i) ∧ s z < 1}

theorem tube_seen (V : Annulus) (i j : ℕ) : Seen (tube (N := N) V i j) := by
  intro y
  by_cases hy : y.val ∈ Contact.region V j
  · simp only [tube,Set.mem_ofPred_eq,hy,true_and,Set.ofPred_exists]
    refine MeasurableSet.iUnion fun z => ?_
    by_cases hz : z.val - y.val ∈ box (2^i)
    · simp only [hz,true_and]
      exact measurableSet_lt (measurable_pi_apply z) measurable_const
    simp [hz]
  simp [tube,hy]

theorem tube_anti (V : Annulus) (i j : ℕ) : Antitone (tube (N := N) V i j) := by
  rintro s r h y ⟨hy,z,hz,hr⟩
  exact ⟨hy,z,hz,(h z).trans_lt hr⟩

def touched (V : Annulus) (i j : ℕ) (y : ↥(box N)) : Reading ↥(box N) :=
  fun s => if y ∈ tube V i j s then 1 else 0

theorem measurable_touched (V : Annulus) (i j : ℕ) (y : ↥(box N)) :
    Measurable (touched V i j y) :=
  Measurable.ite (tube_seen V i j y) measurable_const measurable_const

theorem tube_word (V : Annulus) (i j : ℕ) (a b y : ↥(box N)) (w : List ↥(box N)) :
    Marked.read (graph N) 1 a b (touched V i j y) w ≤
      if ∃ z ∈ w, z.val - y.val ∈ box (2^i) then ordinary (graph N) 1 a b w else 0 := by
  let g := graph N
  let c : ℝ≥0∞ := if ∃ z ∈ w, z.val - y.val ∈ box (2^i) then 1 else 0
  have he : (if ∃ z ∈ w, z.val - y.val ∈ box (2^i) then ordinary g 1 a b w else 0) =
      c * ordinary g 1 a b w := by simp only [c,ite_mul,one_mul,zero_mul]
  rw [he]
  refine (ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top g 1)).mp ?_
  rw [← bare_word g (measurable_touched V i j y),mul_left_comm (Z g 1),
    ← bare_vacuum,mul_left_comm c,← integrate_smul w (measurable_Z g)]
  apply mul_le_mul_right
  refine supported w zero_le_one fun s _ _ hs => ?_
  rw [Pi.mul_apply,touched]
  split
  · rename_i hy
    obtain ⟨_,z,hz,h⟩ := hy
    rw [show c = 1 from ite_eq_left ⟨z,(hs z).mp h,hz⟩,one_mul,mul_one]
  simp

theorem tube_law (V : Annulus) (i j : ℕ) (a b y : ↥(box N)) :
    (∫⁻ t, touched V i j y (t 0) ∂Marked.law (graph N) 1 a b) ≤
      Cover.hit N i y.val (a.val,b.val) := by
  rw [← Marked.law_total _ _ _ _ (measurable_touched V i j y),Cover.hit_eq]
  exact tsum_le_tsum (tube_word V i j a b y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
