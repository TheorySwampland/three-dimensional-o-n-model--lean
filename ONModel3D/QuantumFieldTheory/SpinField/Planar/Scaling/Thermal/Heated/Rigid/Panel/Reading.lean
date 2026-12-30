module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Envelope

/-! Both readings, uniformly over all words of each fixed length, are
bounded by the same aligned envelope. The bound for the inserted
reading uses both orientations of the word being inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open Stress Stress.Fixed
open Detect (Row)
open Heat (cosine)

variable {β N M g A : ℝ} {r R k : ℕ} {ν : Collision.State} {p x q : Charge Site}

def Rep (r k : ℕ) (q : Charge Site) : Prop :=
  ∃ b : Labels r k, word Subtype.val b = q

theorem Rep.inv (h : Rep r k q) : Rep r k q⁻¹ := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b.swap,word_inv ..⟩

theorem Rep.push (h : Rep r k q) (i : Ends r) : Rep r (k+1) (atom Subtype.val i * q) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨join i b,word_join ..⟩

theorem rep_atom (i : Ends r) : Rep r 1 (atom Subtype.val i) := by
  let b : Labels r 0 := (Fin.elim0,Fin.elim0)
  exact ⟨join i b,by rw [word_join,word_zero,mul_one]⟩

theorem Rep.local (h : Rep r k q) : Local q r := by
  obtain ⟨b,rfl⟩ := h
  intro σ τ he
  simp only [turn,word,Exterior.signal_apply,Function.comp_apply]
  exact Finset.prod_congr rfl fun i _ => congrArg₂ (· / ·)
    (congrArg point (he _ (b.1 i).property)) (congrArg point (he _ (b.2 i).property))

theorem Rep.prediction (h : Rep r k q) (hβ : 0 ≤ β) (hR : 2*r+1 ≤ R) :
    Detect.prediction β (cosine q) R ≤ cap β R q := by
  obtain ⟨b,rfl⟩ := h
  let f : Point r → ↥(box (R-1)) := fun z => ⟨z.val,Cut.box_subset (by omega) z.property⟩
  refine (prediction_part β _ R 0).trans ((size_aligned (Q := word f b) hβ ?_).trans_eq ?_)
  · intro z
    rw [word,word,Exterior.signal_apply,Exterior.signal_apply]
    rfl
  exact (Exterior.reading (f ∘ b.1) (f ∘ b.2) (plusLaw β _)).symm

theorem Rep.row (h : Rep r k q) (hν : Row β ν) (hR : 2*r+1 ≤ R) :
    |∫ σ, cosine q σ ∂ν.toMeasure| ≤ 1 * cap β R q := by
  obtain ⟨b,rfl⟩ := h
  have ha := Length.Return.Active.of_mem (Length.in_band hν.band)
  rw [hν.state,one_mul]
  change |NonGaussian.Dipole.corr (freeState β) _| ≤ _
  rw [abs_of_nonneg (ha.corr_nonneg _)]
  exact Exterior.upper hν.pos.le (Λ := box (R-1)) (x := Subtype.val ∘ b.1)
    (y := Subtype.val ∘ b.2) (fun i => Cut.box_subset (by omega) (b.1 i).property)
    (fun i => Cut.box_subset (by omega) (b.2 i).property)

theorem Rep.outer (h : Rep r k q) (hν : Row β ν) (hR : 2*r+1 ≤ R) (hN : 0 ≤ N)
    (hb : Bounded β (Rigid.outer ν p) R N) :
    |Rigid.outer ν p (cosine q)| ≤ N * cap β R q :=
  (hb _ (cosine q).continuous (h.local.mono (by omega) |>.part 0)).trans
    (mul_le_mul_of_nonneg_left (h.prediction hν.pos.le hR) hN)

def both (w : Charge Site → ℝ) (x q : Charge Site) : ℝ :=
  (w (x*q) + w (x/q))/2

def debit (w : Charge Site → ℝ) (g : ℝ) (k : ℕ) (q x : Charge Site) : ℝ :=
  normalized w g 2 x ^ 2 + both (fun y => normalized w g (k+2) y ^ 2) x q

theorem debit_nonneg (w : Charge Site → ℝ) (g : ℝ) (k : ℕ) (q x : Charge Site) :
    0 ≤ debit w g k q x := by unfold debit both; positivity

theorem sized_of_debit {l : Observable → ℝ} (hl : Reader β R l) (hg : 0 < g)
    (hM : 0 ≤ M) (h : ∀ n y, Rep r n y → |l (cosine y)| ≤ M * cap β R y)
    (hx : Rep r 2 x) (ha : Rep r (k+2) (x*q)) (hb : Rep r (k+2) (x/q))
    (hA : debit (cap β R) g k q x ≤ A) :
    Sized l q 0 (M * (g^2 * Real.sqrt A)) (g^k) x := by
  let w := cap β R
  have hp : normalized w g 2 x ^ 2 ≤ A :=
    le_trans (le_add_of_nonneg_right (by unfold both; positivity)) hA
  have hc : both (normalized w g (k+2)) x q ^ 2 ≤ A := by
    refine le_trans ?_ ((le_add_of_nonneg_left (sq_nonneg _)).trans hA)
    unfold both
    nlinarith only [sq_nonneg (normalized w g (k+2) (x*q) - normalized w g (k+2) (x/q))]
  have hp' := Real.le_sqrt_of_sq_le hp
  have hc' := Real.le_sqrt_of_sq_le hc
  constructor
  · refine (h _ _ hx).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [mul_comm (g^2)]
    exact (div_le_iff₀ (by positivity)).mp hp'
  simp only [sub_zero]
  rw [hl.cosines,abs_div,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add (h _ _ ha) (h _ _ hb))) zero_le_two).trans ?_
  rw [← mul_add,mul_div_assoc,mul_assoc M]
  refine mul_le_mul_of_nonneg_left ?_ hM
  simp only [both,normalized,← add_div] at hc'
  rw [div_right_comm] at hc'
  exact ((div_le_iff₀ (by positivity)).mp hc').trans_eq (by rw [pow_add]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
