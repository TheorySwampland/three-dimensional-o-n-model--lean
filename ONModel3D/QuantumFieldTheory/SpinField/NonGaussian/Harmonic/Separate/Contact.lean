module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Result

/-! Charge all permitted orientations of a short dipole to the distance between the original centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Separate

open MeasureTheory Threshold Dipole
open Dipole.Label (Far)
open Qualification (amplitude amplitude_pos)
open Mirror (Edge Kind Decay character)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y a b : ι → Site} {V : ι → ι → ℝ} {i j : ι}
    {r L : ℕ} {B C U K : ℝ}

def contact (K : ℝ) (r : ℕ) (x : ι → Site) (i j : ι) : ℝ :=
  4*K*r / dist (x i) (x j)

structure Close (r : ℕ) (x b a : ι → Site) : Prop where
  left : ∀ i, dist (x i) (b i) ≤ r
  right : ∀ i, dist (x i) (a i) ≤ r
  join : ∀ i, Edge r (b i) (a i)

omit [Fintype ι] [DecidableEq ι] in
theorem Close.either (h : Close r x b a) {u : Site} (he : u = b i ∨ u = a i) :
    dist (x i) u ≤ r := by
  rcases he with rfl|rfl
  · exact h.left i
  exact h.right i

omit [Fintype ι] [DecidableEq ι] in
theorem Close.orient (he : ∀ i, Edge r (x i) (y i))
    (h : ∀ i, (b i = x i ∧ a i = y i) ∨ (b i = y i ∧ a i = x i)) :
    Close r x b a := by
  constructor
  · intro i
    rcases h i with ⟨ht,_⟩|⟨ht,_⟩
    · rw [ht,dist_self]; positivity
    rw [ht,dist_comm,(he i).length]
  · intro i
    rcases h i with ⟨_,ht⟩|⟨_,ht⟩
    · rw [ht,dist_comm,(he i).length]
    rw [ht,dist_self]; positivity
  intro i
  rcases h i with ⟨hb,ha⟩|⟨hb,ha⟩
  · rw [hb,ha]; exact he i
  rw [hb,ha]; exact (he i).symm

omit [Fintype ι] [DecidableEq ι] in
theorem compare {u v s t : Site} {e f : Bool}
    (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hL : 3 ≤ L)
    (hK : 0 < K) (hB : 0 < B) (hd : Decay ν r (L*r) B K)
    (hij : Far ((L+2)*r) (x i) (x j))
    (hu : dist (x i) u ≤ r) (hv : dist (x j) v ≤ r)
    (hs : Kind r e u s) (ht : Kind r f v t) :
    corr ν (character u s / character v t) ≤
      (contact K r x i j / 2) * (Mirror.unit B e * Mirror.unit B f * axial ν r) := by
  have hg : (↑(L*r:ℕ):ℝ) + 2*r ≤ dist (x i) (x j) := by
    rw [Far,Nat.add_mul,Nat.cast_add,Nat.cast_mul 2,Nat.cast_two] at hij
    exact hij
  have h₁ : Far (L*r) u v := by
    rw [dist_comm (x j)] at hv
    unfold Far
    linarith only [hu,hv,hg,dist_triangle (x i) u (x j),dist_triangle u v (x j)]
  have h₂ : (0:ℝ) < dist u v :=
    (by exact_mod_cast (show 0 < L*r from Nat.mul_pos (by omega) hr) :
      (0:ℝ) < (↑(L*r:ℕ):ℝ)).trans_le h₁
  have h₃ : 0 < dist (x i) (x j) := lt_of_lt_of_le (by positivity) hg
  have h₄ : dist (x i) (x j) ≤ 2 * dist u v := by
    have hl : 2*(r:ℝ) ≤ dist u v := le_trans
      (by exact_mod_cast (Nat.mul_le_mul_right r (show 2 ≤ L by omega))) h₁
    rw [dist_comm (x j)] at hv
    linarith only [hu,hv,hl,dist_triangle (x i) u (x j),dist_triangle u v (x j)]
  refine (hd hs ht h₁).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (mul_pos (Mirror.unit_pos hB _) (Mirror.unit_pos hB _)).le (axial_pos hν _).le))
  unfold contact
  field_simp
  linarith only [h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Separate
end
