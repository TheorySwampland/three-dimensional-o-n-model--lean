module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Budget
import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Pair

/-! The two ends of either orientation of an incident edge are in
the closed neighborhood. For a repeated mark the neighborhoods share
an endpoint, so one diagonal entry pays for the bond in slice.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Bound

open Finset

variable {N : ℕ+} {V E : Type} [Fintype E] [DecidableEq V]
  {D c M : ℝ} {A : Frame N V E D} {f : V → ℝ} {x y a b : V} {e : E}

theorem endpoints (he : e ∈ incident A x) : A.u e ∈ near A x ∧ A.v e ∈ near A x := by
  rw [near_mem, near_mem]
  rcases (incident_mem A x e).mp he with h | h
  · exact ⟨.inl h, .inr ⟨e, .inl ⟨h, rfl⟩⟩⟩
  exact ⟨.inr ⟨e, .inr ⟨h, rfl⟩⟩, .inl h⟩

theorem oriented (he : e ∈ incident A x) (d : Bool) :
    origin A (e, d) ∈ near A x ∧ dest A (e, d) ∈ near A x := by
  cases d
  · exact (endpoints he).symm
  exact endpoints he

variable [Fintype V]

def localSum (A : Frame N V E D) (f : V → ℝ) (x y : V) : ℝ :=
  ∑ z ∈ near A x, ∑ w ∈ near A y, A.T f z w

theorem localSum_nonneg (A : Frame N V E D) (f : V → ℝ) (x y : V) :
    0 ≤ localSum A f x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Probe.T_nonneg A f _ _

theorem le_localSum (f : V → ℝ) (ha : a ∈ near A x) (hb : b ∈ near A y) :
    A.T f a b ≤ localSum A f x y :=
  (single_le_sum (f := A.T f a) (fun _ _ => Probe.T_nonneg A f _ _) hb).trans
    (single_le_sum (f := fun z => ∑ w ∈ near A y, A.T f z w)
      (fun _ _ => sum_nonneg fun _ _ => Probe.T_nonneg A f _ _) ha)

theorem repeated (hf : 0 ≤ f) (hdiag : ∀ z, c ≤ A.T f z z) (hc : 0 < c)
    (hx : ∀ z ∈ near A x, A.m f z ≤ M) (he : e ∈ incident A x) (hd : e ∈ incident A y) :
    A.J e * pair A f (A.u e) (A.v e) ≤ D / c * M ^ 2 * localSum A f x y := by
  obtain ⟨hu, hv⟩ := endpoints he
  have hM := (Probe.m_nonneg A hf _).trans (hx _ hu)
  have hsum := (hdiag _).trans (le_localSum f hu (endpoints hd).1)
  have hD := A.nonneg
  have ht : pair A f (A.u e) (A.v e) ≤ M ^ 2 := by
    rw [sq]
    exact (Mark.pair A hf _ _).2.trans (mul_le_mul (hx _ hu) (hx _ hv)
      (Probe.m_nonneg A hf _) hM)
  calc
    _ ≤ D * M ^ 2 := (mul_le_mul_of_nonneg_left ht (A.ferro e)).trans
      (mul_le_mul_of_nonneg_right (A.strength e) (sq_nonneg _))
    _ = D / c * M ^ 2 * c := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Bound
end
