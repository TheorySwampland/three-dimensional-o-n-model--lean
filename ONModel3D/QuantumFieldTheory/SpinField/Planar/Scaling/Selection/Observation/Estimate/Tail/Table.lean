module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Support

/-! A single finite test for both the magnetic word and the reference
pair. All centers, stress cells, channels and shell offsets in the
comparison range over explicitly specified finite sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian MeasureTheory Discrete

variable {a s : Spacing} {n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {P : Partition a} {U : Raw} {l : Fin n → Fin 2} {i : Separate.Test} {p : RealTest}
    {b : ℝ → ℝ} {t₀ t κ τ L C E : ℝ}

theorem finite_word (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (i : Separate.Test) : (Function.support (weight ν a i.f)).Finite := by
  refine (Lattice.finite_active i a).subset ?_
  intro x hx j
  left
  intro h
  apply hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (show sampleCoeff ν a (i.f j) (x j) = 0
    by rw [sampleCoeff, h, mul_zero])

def points (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (i : Separate.Test) :
    Finset (Fin i.n → Site) := (finite_word ν a i).toFinset

theorem mem_points {x : Fin i.n → Site} :
    x ∈ points ν a i ↔ weight ν a i.f x ≠ 0 := (finite_word ν a i).mem_toFinset

def gradient (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (U : Raw)
    (l : Fin n → Fin 2) (W : Window n) (x : Fin n → Site) : ℝ :=
  a.val ^ 3 * ∑ y ∈ (W.finite x).toFinset, W.χ x y *
    ∑ j, ∑ i, diff a i (W.v x j) y * moment ν l x (tensor a U i j) y

theorem gradient_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (U : Raw)
    (l : Fin n → Fin 2) (W : Window n) (x : Fin n → Site) :
    gradient ν a U l W x = a.val ^ 3 * ∑' y, W.χ x y *
      ∑ j, ∑ i, diff a i (W.v x j) y * moment ν l x (tensor a U i j) y := by
  unfold gradient
  congr 1
  symm
  apply tsum_eq_sum
  intro y hy
  have h : W.χ x y = 0 := by_contra fun h => hy ((W.finite x).mem_toFinset.mpr h)
  rw [h, zero_mul]

def Table (P : Partition a) (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw)
    (l : Fin n → Fin 2) (X : Finset (Fin n → Site)) (w : (Fin n → Site) → ℝ)
    (b : ℝ → ℝ) (t₀ t κ τ L C E : ℝ) : Prop :=
  ∃ (W : Window n) (u : Fin n → Fin 2),
    (∀ x ∈ X, ∀ y ∈ cells P W x, ∀ c : Channel,
      Coordinate P W x y (fun d => if d = c then 1 else 0)) ∧
    |∑ x ∈ X, w x * (velocity ν l x - gradient ν a U l W x)| ≤ C * E ∧
    ∀ x ∈ X, ∀ j k, k ∈ P.levels → ∀ z ∈ (P.shell k).offsets,
      ∃ s ≥ t₀, |s - t| ≤ k * τ + L ∧
        |(P.shell k).r ^ 3 * (P.shell k).length * (W.mask x j k z *
            moment ν l x (observable a U (P.channel k)) (P.anchor k (x j) + z)) -
          (P.shell k).b z * spinMoment ν l x| ≤
          C * spinMoment ν u x * ((b s + E) * Real.exp (-κ * (k * τ)))

def pairWeight (ν : ProbabilityMeasure (SpinConfiguration 2)) (a s : Spacing)
    (p : RealTest) (m : ℕ) (x : Fin 2 → Site) : ℝ :=
  Contact.retained m x * weight ν a (fun _ => truncate s p) x

theorem Table.controls (h : Table P ν U i.l (points ν a i) (weight ν a i.f)
    b t₀ t κ τ L C E) : P.Controls ν U i.l i.f b t₀ t κ τ L C E := by
  obtain ⟨W, u, hc, hw, hl⟩ := h
  refine ⟨W, u, fun x hx => (covers_iff _ _ _).mpr (hc x (mem_points.mpr hx)), ?_,
    fun x hx => hl x (mem_points.mpr hx)⟩
  have he (H : (Fin i.n → Site) → ℝ) : (∑' x, weight ν a i.f x * H x) =
      ∑ x ∈ points ν a i, weight ν a i.f x * H x := by
    apply tsum_eq_sum
    intro x hx
    rw [not_not.mp (mt mem_points.mpr hx), zero_mul]
  rw [transported, deformation, he, he, ← Finset.sum_sub_distrib]
  simpa only [gradient_eq, mul_sub] using hw

theorem Table.probe (hm : 0 < m)
    (h : Table P ν U (fun _ => 0) (nodes ν a s p m) (pairWeight ν a s p m)
      b t₀ t κ τ L C E) :
    Contact.Probe P ν U (truncate s p) m b t₀ t κ τ L C E := by
  obtain ⟨W, u, hc, hw, hl⟩ := h
  refine ⟨W, u, fun x hx hd => (covers_iff _ _ _).mpr (hc x (mem_nodes.mpr ⟨hx, hd⟩)), ?_,
    fun x hx hd => hl x (mem_nodes.mpr ⟨hx, hd⟩)⟩
  rw [away_sum hm, away_sum hm, ← Finset.sum_sub_distrib]
  simpa only [pairWeight, gradient_eq, Contact.gradient, mul_sub, mul_assoc] using hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
end
