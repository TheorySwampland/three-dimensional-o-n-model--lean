module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Capture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Two groups of magnetic probes on opposite sides of a fixed tensor.
The quadratic remainder for translations of the positive group is uniform
over small translations of the negative group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter Metric QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped InnerProductSpace

/-- A group of positive probes far from the separating plane. -/
def High (p : Probe) : Prop :=
  (∀ i, 4 < p.position i 0) ∧ ∀ i j, i ≠ j → 1 < ‖p.position i - p.position j‖

def center : Point 2 := axisPoint (-1)

theorem center_zero : center 0 = -1 := by simp [center,axisPoint]

def lower (p : Probe) (v : Point 2) : Config 2 p.n :=
  fun i => -p.position i + (center+center) + v

def pair (p q : Probe) (u v : Point 2) : Config 2 (p.n+q.n) :=
  Fin.append (lower p v) (fun i => q.position i + u)

def twoWord (F : Entries) (p q : Probe) (i j : Fin 3) (u v : Point 2) : ℝ :=
  F (p.n+q.n) (Fin.append p.label q.label) (pair p q u v) i j center

variable {p q : Probe} {u v : Point 2}

theorem High.above (hp : High p) (hu : ‖u‖ < 1/2) (i : Fin p.n) : 0 < p.position i 0 + u 0 := by
  have hh : |u 0| < 1/2 := (norm_le_pi_norm u 0).trans_lt hu
  linarith [hp.1 i,(abs_lt.mp hh).1]

theorem High.below (hp : High p) (hv : ‖v‖ < 1/2) : Below (lower p v) := by
  constructor
  · intro i
    have hh : |v 0| < 1/2 := (norm_le_pi_norm v 0).trans_lt hv
    simp only [lower,Pi.add_apply,Pi.neg_apply,center_zero]
    linarith [hp.1 i,(abs_lt.mp hh).2]
  · intro i j hij
    have he : lower p v i - lower p v j = -(p.position i - p.position j) := by
      unfold lower
      abel
    rw [he,norm_neg]
    exact hp.2 i j hij

theorem separated_pair (hp : High p) (hq : High q) (hu : ‖u‖ < 1/2) (hv : ‖v‖ < 1/2) :
    Function.Injective (Fin.cons center (pair p q u v)) :=
  (hp.below hv).separated (moved q u (hq.above hu))

theorem continuous_pair (p q : Probe) :
    Continuous (fun z : Point 2 × Point 2 => pair p q z.1 z.2) := by
  refine continuous_pi fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [pair,Fin.append_left,lower]
    fun_prop
  · simp only [pair,Fin.append_right]
    fun_prop

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {X : ℕ → Table} {F : Entries} {D : ℝ}

theorem above_quadratic (h : Samples b a z X F D) (hw : Realization S b a z Q)
    (hS : IsRawField S) (hD : 0 ≤ D) (M : Reflection Q) (hp : High p) (hq : High q) (i j : Fin 3) :
    ∃ (C : ℝ) (A : Point 2 → Point 2 → Point 2 →L[ℝ] ℝ), 0 ≤ C ∧
      Quadratic (twoWord F p q i j) A (1/4) C := by
  obtain ⟨B,hB,hv⟩ := word_vector h hw hS hD M p.n
  obtain ⟨C,hC,hc⟩ := probe_quadratic M q (show (0:ℝ) < 1/4 by norm_num)
    fun k => by linarith [hq.1 k]
  have hex (v : Point 2) : ∃ A : Point 2 → Point 2 →L[ℝ] ℝ,
      ∀ u h : Point 2, ‖u‖ < 1/4 → ‖v‖ < 1/4 → ‖h‖ < 1/4 →
      |twoWord F p q i j (u+h) v - twoWord F p q i j u v - A u h| ≤ C*B*‖h‖^2 := by
    by_cases hn : ‖v‖ < 1/4
    · obtain ⟨χ,hχ,he⟩ := hv p.label (hp.below (v := v) (by linarith)) i j
      obtain ⟨A,hA⟩ := hc χ
      refine ⟨A,fun u h hu _ hh => ?_⟩
      have he' := hA u h hu hh (hq.above (by linarith))
        (hq.above ((norm_add_le _ _).trans_lt (by linarith)))
      rw [he,he] at he'
      exact he'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ hC) (sq_nonneg _))
    · exact ⟨0,fun _ _ _ hv' => (hn hv').elim⟩
  choose A hA using hex
  exact ⟨_,fun u v => A v u,mul_nonneg hC hB,fun u v h => hA v u h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
