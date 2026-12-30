module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Inversion about the tensor insertion exchanges the two groups of spins.
It reverses both tensor indices, so the reading keeps its sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter Matrix QFTInfra.Foundation

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Table} {F : Entries} {D : ℝ} {p q : Probe} {u v : Point 2}

private theorem inversion (h : Samples b a z X F D) (ha : Vanishing a)
    (ht : Curl.TensorLaw F) {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n}
    (hi : Function.Injective (Fin.cons center y)) (i j : Fin 3) :
    F n l (fun k => -y k + (center+center)) i j center = F n l y i j center := by
  have hh := ht.turns l y center hi (-1) (by simp) i j
  have hneg : (-1 : Stress.Tensor).mulVec = fun x => -x := by
    funext x
    rw [neg_mulVec,one_mulVec]
  rw [hneg] at hh
  have hi' : Function.Injective (Fin.cons (-center) (fun k => -y k)) := by
    obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
    exact Fin.cons_injective_iff.mpr ⟨fun ⟨k,hk⟩ => hx ⟨k,neg_injective hk⟩,
      fun _ _ he => hy (neg_injective he)⟩
  have ha' := Reads.translates h.reads ha i j l _ _ hi' (center+center)
  rw [neg_add_cancel_left] at ha'
  refine ha'.trans (hh.trans ?_)
  simp [Matrix.one_apply,ite_mul,mul_ite]

theorem twoWord_exchange (h : Samples b a z X F D) (ha : Vanishing a)
    (ht : Curl.TensorLaw F) (hp : High p) (hq : High q)
    (hu : ‖u‖ < 1/2) (hv : ‖v‖ < 1/2) (i j : Fin 3) :
    twoWord F p q i j u v = twoWord F q p i j (-v) (-u) := by
  have hi := separated_pair hp hq hu hv
  have hj := separated_pair hq hp (u := -v) (v := -u) (by rwa [norm_neg]) (by rwa [norm_neg])
  have hl : Fin.append q.label p.label ∘ finAddFlip = Fin.append p.label q.label := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp
  have he : pair q p (-v) (-u) ∘ finAddFlip = fun k => -pair p q u v k + (center+center) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;> simp [pair,lower] <;> abel
  have hh := reindex h ha (Fin.append q.label p.label) hj finAddFlip i j
  rw [hl,he] at hh
  exact (inversion h ha ht _ hi i j).symm.trans hh

theorem below_quadratic (h : Samples b a z X F D) (hw : Realization S b a z Q)
    (hS : IsRawField S) (hD : 0 ≤ D) (M : Reflection Q) (ht : Curl.TensorLaw F)
    (hp : High p) (hq : High q) (i j : Fin 3) :
    ∃ (C : ℝ) (A : Point 2 → Point 2 → Point 2 →L[ℝ] ℝ), 0 ≤ C ∧
      Quadratic (fun v u => twoWord F p q i j u v) A (1/4) C := by
  obtain ⟨C,A,hC,hA⟩ := above_quadratic h hw hS hD M hq hp i j
  refine ⟨C,fun v u => -A (-v) (-u),hC,?_⟩
  intro v u w hv hu hw'
  have hh := hA (-v) (-u) (-w) (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [norm_neg])
  have hvw : ‖v+w‖ < 1/2 := (norm_add_le _ _).trans_lt (by linarith)
  have hu' : ‖u‖ < 1/2 := by linarith
  rw [← neg_add,map_neg,norm_neg] at hh
  dsimp only
  rw [twoWord_exchange h hw.fine ht hp hq hu' hvw,twoWord_exchange h hw.fine ht hp hq hu'
    (v := v) (by linarith)]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
