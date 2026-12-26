module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Result

/-! High cumulants with exceptional slots in the entire translated box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal Table.Partition

variable {N : ℕ+} {β A ε B C c : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r n : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- A restriction of the larger slab agrees with the original table
whenever all nonexceptional sites lie in the ordinary layers. -/
def Clipped (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (M : Mesh A R r p ε) (T : Finset (Fin n)) (u : ℝ) : Prop :=
  ∃ F : (Fin n → ↥(front₀ p 0 R R)) → ℝ,
    (∀ y, (∀ e ∉ T, (y e).val ∈ M.whole) → zero i j ν R (front₀ p 0 R R) y = F y) ∧
    size F ≤ u

open scoped Classical in
theorem clip_move (h : Setting β ν i j) (M : Mesh A R r p ε) (T : Finset (Fin n))
    (hu : Tensor.square (fun x : Fin n → ↥(slab 1 1 (2*R)) =>
        if ∀ e ∉ T, ((x e).val 0 : ℝ) ≤ M.thickness * (2*R:ℕ)
        then zero i j ν (2*R) (slab 1 1 (2*R)) x else 0) ≤ C) :
    Clipped i j ν M T (3^n * C) := by
  let S := front₀ p 0 R R
  let V := slab 1 1 (2*R)
  let F (x : Fin n → ↥V) := if ∀ e ∉ T, ((x e).val 0 : ℝ) ≤ M.thickness * (2*R:ℕ)
    then zero i j ν (2*R) V x else 0
  let e (x : ↥S) : ↥V := ⟨_, front_move M.scales.radius x⟩
  have he : Function.Injective e := injective_move (t := 1-p) e (fun _ => rfl)
  refine ⟨fun x => ratio i j ν R ^ n * F (e ∘ x), ?_, ?_⟩
  · intro y hy
    rw [zero_move h M.scales.radius e (t := 1-p) (fun _ => rfl) y]
    refine congrArg (_ * ·) (Eq.symm (ite_eq_left ?_))
    intro a ha
    exact (mem_slab.mp (M.thin_move ⟨_, hy a ha⟩)).2.2.1
  · have hd : 0 ≤ ratio i j ν R := ratio_nonneg
    have hh : Function.Injective (fun x : Fin n → ↥S => e ∘ x) := he.comp_left
    rw [size_const_mul (pow_nonneg hd n)]
    exact mul_le_mul (pow_le_pow_left₀ hd (ratio_le h M.scales.radius) n)
      ((size_restrict hh F).trans hu) (size_nonneg _) (by positivity)

/-- The high cumulants allow all slots in T to leave the thin region. -/
def HighInput (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (M : Mesh A R r p ε) (c B C : ℝ) : Prop :=
  ∀ n ≥ 4, ∀ T : Finset (Fin n),
    Clipped i j ν M T (3^n * ((C*n)^(B*n) * M.thickness^(c*n - B*T.card)))

theorem high_input (h : Setting β ν i j) :
    ∃ c > (0:ℝ), ∃ B : ℝ, ∃ η₁ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C ≥ (1:ℝ),
      Late i j ν η C₀ fun R => ∀ {A ε : ℝ} {r : ℕ} {p : ℤ} (M : Mesh A R r p ε),
        HighInput i j ν M c B C := by
  obtain ⟨c, hc, B, η₁, hη₁, hh⟩ := Cumulant.Count.cumulant_except h
  refine ⟨c, hc, B, η₁, hη₁, fun η hη hη' C₀ => ?_⟩
  obtain ⟨C₁, hw⟩ := twice h hη C₀
  obtain ⟨C, hC, he⟩ := hh η hη hη' C₁
  obtain ⟨R₀, hR₀⟩ := hw he
  refine ⟨C, hC, R₀, fun R hR hr A ε r p M n hn T => ?_⟩
  have hu := hR₀ R hR hr M.thickness M.width_range.1 M.width_range.2 n hn T
  exact clip_move h M T hu

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
