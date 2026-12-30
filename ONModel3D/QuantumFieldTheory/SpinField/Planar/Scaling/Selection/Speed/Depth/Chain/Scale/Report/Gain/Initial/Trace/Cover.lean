module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area.Cover

/-! A history whose projections read the requested local boxes satisfies the finite covering criterion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Meet.Sparse Reference
open Meet.Reading (record)
open scoped Classical

variable {D P Q : Pair}

theorem Readable.trans (h : Readable P D) (h' : Readable D Q) : Readable P Q := by
  obtain ⟨K,hK,hK',hE⟩ := h
  obtain ⟨L,hL,hL',hF⟩ := h'
  refine ⟨fun x z => ∑ y ∈ D.atoms, K x y * L y z,fun x hx z hz => ?_,fun x hx => ?_,
    fun z hz => ?_⟩
  · exact sum_nonneg fun y hy => mul_nonneg (hK x hx y hy) (hL y hy z hz)
  · rw [sum_comm]
    simp_rw [← mul_sum]
    exact (sum_le_sum fun y hy => mul_le_of_le_one_right (hK x hx y hy)
      (hL' y hy)).trans (hK' x hx)
  refine ⟨?_,?_,by simp⟩
  · rw [(hF z hz).1]
    simp only [mul_sum]
    rw [sum_comm (s := P.atoms)]
    refine sum_congr rfl fun y hy => ?_
    rw [(hE y hy).1,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  rw [(hF z hz).2.1]
  simp only [mul_sum]
  rw [sum_comm (s := P.atoms)]
  refine sum_congr rfl fun y hy => ?_
  rw [(hE y hy).2.1,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc ..

theorem Readable.view (h : Readable P D) {Y : Type} (f : D.Ω → Y) :
    Readable P (Trace.view D f) :=
  h.trans (Realizes.refl D f).observes

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {p q : ℕ → Letters A} {n K N k : ℕ} {ε u c : ℝ}

def boxes (p q : ℕ → Letters A) (n K : ℕ) (ε u : ℝ) : Scheme where
  tolerance := ε
  level := u
  allowed W V := ∃ j ≤ K, Readable (record (p j) (q j) (box n)) W ∧
    Readable (record (p j) (q j) (box n)) V

theorem Built.cover (h : Built (boxes p q n K ε u) D N k c) :
    Cover p q n K D N ε u c k := by
  obtain ⟨H,w,hw,hn,hs,ha,he⟩ := h
  refine ⟨H,hw.readable,Nat.cast_le.mpr hn,hs,?_,ha⟩
  simpa only [risk,boxes,add_zero,strikes_eq,Area.crowded] using he

theorem Built.full (h : Built (boxes p q n K ε u) D N k c) :
    Cover p q n K D N ε 0 0 N := by
  obtain ⟨H,w,hw,hn,hs,ha,_⟩ := h
  refine ⟨H,hw.readable,Nat.cast_le.mpr hn,hs,?_,ha⟩
  have he (x : H.law.Ω) : strikes H 0 x ≤ N := by
    rw [strikes_eq]
    exact (card_filter_le ..).trans ((card_range _).le.trans hn)
  have h' := fun x => not_lt_of_ge (he x)
  simp only [strikes_eq] at h'
  simp [Area.crowded,h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
