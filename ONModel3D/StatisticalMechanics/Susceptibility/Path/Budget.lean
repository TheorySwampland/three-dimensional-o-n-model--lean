module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Graph
public import ONModel3D.StatisticalMechanics.Susceptibility.Turn.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic

/-! Spin readings for the two tags, and the resulting comparison of the
polarized angular cost with deterministic estimates on a single route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open LeeYang

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ)

def incident (x : V) := Finset.univ.filter (fun e => A.u e = x ∨ A.v e = x)

omit [Fintype V] in
theorem incident_mem (x : V) (e : E) : e ∈ incident A x ↔ A.u e = x ∨ A.v e = x := by
  simp [incident]

def near (x : V) : Finset V :=
  insert x ((incident A x).image fun e => if A.u e = x then A.v e else A.u e)

omit [Fintype V] in
theorem near_mem (x y : V) : y ∈ near A x ↔ y = x ∨
    ∃ e, (A.u e = x ∧ A.v e = y) ∨ (A.v e = x ∧ A.u e = y) := by
  rw [near, Finset.mem_insert, Finset.mem_image]
  refine or_congr_right (exists_congr fun e => ?_)
  rw [incident_mem]
  by_cases he : A.u e = x
  · have hv : A.v e ≠ x := (A.off e).symm.trans_eq he
    simp [he, hv]
  · simp [he]

omit [Fintype V] in
theorem near_symm (x y : V) : y ∈ near A x ↔ x ∈ near A y := by
  rw [near_mem, near_mem]
  constructor
  · rintro (h | ⟨e, he | he⟩)
    · exact .inl h.symm
    · exact .inr ⟨e, .inr he.symm⟩
    · exact .inr ⟨e, .inl he.symm⟩
  · rintro (h | ⟨e, he | he⟩)
    · exact .inl h.symm
    · exact .inr ⟨e, .inr he.symm⟩
    · exact .inr ⟨e, .inl he.symm⟩

omit [Fintype V] in
theorem card_near (x : V) : (near A x).card ≤ 7 := by
  apply (Finset.card_insert_le _ _).trans
  exact Nat.succ_le_succ (Finset.card_image_le.trans (A.degree x))

def pair (a b : V) : ℝ := mean (A.action f) (fun σ =>
  (σ a).val A.i * (σ b).val A.i - (σ a).val A.k * (σ b).val A.k)

def tag (a b x y : V) : ℝ := mean (A.action f) (fun σ =>
  ((σ a).val A.i * (σ b).val A.i - (σ a).val A.k * (σ b).val A.k) *
  ((σ x).val A.j * (σ y).val A.j))

/-- The two distinct occurrences have been removed in the order d,e. -/
def separated (d e : Arc E) : ℝ :=
  A.J d.1 * A.J e.1 * tag A f (origin A d) (dest A e) (dest A d) (origin A e)

open Classical in
/-- The tags can designate the same copy of the bond. -/
def edgeCost (e d : E) : ℝ :=
  (if e = d then A.J e * pair A f (A.u e) (A.v e) else 0) +
    ∑ a : Bool, ∑ b : Bool, separated A f (e,a) (d,b)

def cost (x y : V) : ℝ :=
  ∑ e ∈ incident A x, ∑ d ∈ incident A y, edgeCost A f e d

def bound (D c : ℝ) : ℝ := 36 * (D / c + 288 * D ^ 2)

theorem bound_nonneg {c : ℝ} (hD : 0 ≤ D) (hc : 0 < c) : 0 ≤ bound D c := by
  unfold bound
  positivity

structure Budget : Prop where
  polar_le : ∀ {ι : Type} [Fintype ι] (b c : ι → E → ℝ) (m : ℝ)
    (L : V → ℝ) (H : V → V → ℝ),
    (∀ P : Route A.u A.v, (∑ d, P.line (b d) * P.line (c d)) / m ≤
      (∑ x, P.legs x * L x) + ∑ x, ∑ y, P.visit x * P.visit y * H x y) →
    (∑ d, Turn.polar A f (b d) (c d)) / m ≤
      (∑ x, f x * A.m f x * L x) + ∑ x, ∑ y, cost A f x y * H x y
  cost_le : ∀ {c : ℝ}, (∀ x, c ≤ A.T f x x) → 0 < c → ∀ (x y : V) (M : ℝ),
    (∀ z ∈ near A x, A.m f z ≤ M) → (∀ z ∈ near A y, A.m f z ≤ M) →
    cost A f x y ≤ bound D c * M ^ 2 * ∑ z ∈ near A x, ∑ w ∈ near A y, A.T f z w

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
