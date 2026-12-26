module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Result

/-! Operator bounds at orders two and three on the translated box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal Table.Partition

variable {N : ℕ+} {β A ε w C c : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r n : ℕ} {p : ℤ} {M : Mesh A R r p ε} {S : Finset Site}

theorem slot_move (h : Setting β ν i j) (hR : 1 ≤ R) (hn : n = 2 ∨ n = 3)
    (he : ∀ x : ↥S, slide (1-p) x.val ∈ slab 1 w (2*R))
    (a : Fin n) (hC : 0 ≤ C) (hu : Schatten.top
      (unfold a fun x => |zero i j ν (2*R) (slab 1 w (2*R)) x|) ≤ C) :
    Bound (Tensor.slot a (zero i j ν R S)) (27*C) := by
  let e (x : ↥S) : ↥(slab 1 w (2*R)) := ⟨_, he x⟩
  let F := zero i j ν (2*R) (slab 1 w (2*R)) (r := n)
  have ht : Bound (Tensor.slot a F) C :=
    bound_abs (bound_iff_top.mpr ⟨hC, hu⟩)
  have hr := slot_restrict (injective_move (t := 1-p) e (fun _ => rfl)) ht
  have hd : 0 ≤ ratio i j ν R := ratio_nonneg
  have hb : ratio i j ν R ^ n ≤ 27 :=
    (pow_le_pow_left₀ hd (ratio_le h hR) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show n ≤ 3 by omega)).trans_eq (by norm_num))
  have hy : zero i j ν R S (r := n) = fun x => ratio i j ν R ^ n * F (e ∘ x) :=
    funext (zero_move h hR e (t := 1-p) fun _ => rfl)
  rw [hy]
  exact (bound_scale hr (pow_nonneg hd n)).mono (mul_le_mul_of_nonneg_right hb hC)

/-- The two low cumulants on the entire translated box, and on the
ordinary part alone. -/
structure LowInput (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (M : Mesh A R r p ε) (c C : ℝ) : Prop where
  ordinary : ∀ n : ℕ, n = 2 ∨ n = 3 → ∀ a : Fin n,
    Bound (Tensor.slot a (zero i j ν R M.whole)) (C * M.thickness^(((n:ℝ)-1)/2+c))
  full : ∀ n : ℕ, n = 2 ∨ n = 3 → ∀ a : Fin n,
    Bound (Tensor.slot a (zero i j ν R (front₀ p 0 R R))) C

theorem low_input (h : Setting β ν i j) :
    ∃ c > (0:ℝ), ∃ η₁ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ : ℝ, ∃ C ≥ (1:ℝ),
      Late i j ν η C₀ fun R => ∀ {A ε : ℝ} {r : ℕ} {p : ℤ} (M : Mesh A R r p ε),
        LowInput i j ν M c C := by
  obtain ⟨c, hc, η₁, hη₁, hh⟩ := Cumulant.Count.cumulant_low h
  refine ⟨c, hc, η₁, hη₁, fun η hη hη' C₀ => ?_⟩
  obtain ⟨C₁, hw⟩ := twice h hη C₀
  obtain ⟨C, hC, he⟩ := hh η hη hη' C₁
  obtain ⟨R₀, hR₀⟩ := hw he
  refine ⟨27*C, by linarith, R₀, fun R hR hr A ε r p M => ?_⟩
  have ha := hR₀ R hR hr
  have hR₁ := M.scales.radius
  have hw' := M.thickness_pos
  constructor
  · intro n hn a
    rw [mul_assoc]
    exact slot_move h hR₁ hn M.thin_move a (by positivity)
      (ha M.thickness M.width_range.1 M.width_range.2 n hn a a).1
  · intro n hn a
    have hu : 1/((2*R:ℕ):ℝ) ≤ 1 := M.width_range.1.trans M.width_range.2
    have hf := (ha 1 hu le_rfl n hn a a).1
    rw [Real.one_rpow, mul_one] at hf
    exact slot_move h hR₁ hn (front_move hR₁) a (by positivity) hf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
