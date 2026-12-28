module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.StrongMixing

/-!
# Reading a field through a lattice mirror

A bounded test on one closed side of a site plane may read infinitely many
spins. It is approximated in the square mean by tests of finitely many spins
on the same side. Reflection positivity then bounds its pairing with an
observable on the other side, and the distance of that observable to any
candidate on the near side is bounded by a reflected square.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer

open MeasureTheory Stress.Fixed Stress.Fixed.Shell
open QFTModel.ONModel3D.StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Slide (Local lower upper pair raw)

variable {X Y G Q : Observable} {A : Set Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {i : Fin 3} {h : ℤ}

theorem bounded_sq (hX : IsBoundedObservable X) : IsBoundedObservable (fun σ => X σ ^ 2) := by
  simpa only [sq] using hX.mul hX

theorem bounded_memLp (hX : IsBoundedObservable X) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    MemLp X 2 ν.toMeasure := by
  obtain ⟨hm, C, hC⟩ := hX
  exact MemLp.of_bound hm.aestronglyMeasurable C (.of_forall fun σ => by
    simpa only [Real.norm_eq_abs] using hC σ)

/-- A bounded test of the spins in A is close to a test of finitely many of them. -/
theorem local_approx (hX : IsBoundedObservable X) (hd : DependsOn X A)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, Local A Y ∧ (∫ σ, (X σ - Y σ) ^ 2 ∂ν.toMeasure) < ε := by
  classical
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  let T : SpinConfiguration 2 → SpinConfiguration 2 := fun σ x => if x ∈ A then σ x else s
  have hT : Measurable T := Measurable.of_eval fun x => by
    by_cases hx : x ∈ A
    · simpa only [T, ite_eq_left hx] using measurable_pi_apply x
    · simpa only [T, ite_eq_right hx] using measurable_const
  have hXT (σ) : X (T σ) = X σ := hd fun x hx => ite_eq_left hx
  obtain ⟨S, F, hF⟩ := PhaseDiagram.exists_cylinder_L2 (ν := ν.map T)
    (bounded_memLp hX _) hε
  have hb : IsBoundedObservable (observe F) := .of_continuous (observe F).continuous
  refine ⟨fun σ => observe F (T σ), Local.of_finite (S := S) ⟨hb.1.comp hT, ?_⟩ ?_ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hb.2
    exact ⟨C, fun σ => hC _⟩
  · intro σ τ he
    refine congrArg F (funext fun x => ?_)
    simp only [T, he x.val x.property]
  · intro σ τ he
    refine congrArg (observe F) (funext fun x => ?_)
    by_cases hx : x ∈ A
    · simp only [T, ite_eq_left hx, he x hx]
    · simp only [T, ite_eq_right hx]
  · have hm : Measurable fun σ => (X σ - observe F σ) ^ 2 := (hX.1.sub hb.1).pow_const 2
    rw [ProbabilityMeasure.toMeasure_map, integral_map hT.aemeasurable
      hm.aestronglyMeasurable] at hF
    simpa only [hXT] using hF

theorem flip_square (hr : IsReflectionPositiveState ν.toMeasure) (hX : IsBoundedObservable X)
    (i : Fin 3) (h : ℤ) :
    (∫ σ, Slide.flip i h X σ ^ 2 ∂ν.toMeasure) = ∫ σ, X σ ^ 2 ∂ν.toMeasure :=
  Construction.Transfer.invariant ((Normal.axis i).mirror_preserving hr (2 * h)) (bounded_sq hX).1

theorem pair_le_square (hr : IsReflectionPositiveState ν.toMeasure) (hX : IsBoundedObservable X)
    (i : Fin 3) (h : ℤ) : pair ν i h X X ≤ ∫ σ, X σ ^ 2 ∂ν.toMeasure := by
  have hf := Slide.bounded_flip hX i h
  have he : 2 * pair ν i h X X ≤
      (∫ σ, X σ ^ 2 ∂ν.toMeasure) + ∫ σ, Slide.flip i h X σ ^ 2 ∂ν.toMeasure := by
    rw [← integral_add ((bounded_sq hX).integrable ν) ((bounded_sq hf).integrable ν)]
    unfold pair raw
    rw [← integral_const_mul]
    refine integral_mono (((hX.mul hf).integrable ν).const_mul 2)
      (((bounded_sq hX).integrable ν).add ((bounded_sq hf).integrable ν)) fun σ => ?_
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (X σ - Slide.flip i h X σ)]
  rw [flip_square hr hX] at he
  linarith only [he]

private theorem young (hG : Local (upper i h) G) (hY : Local (lower i h) Y)
    (hr : IsReflectionPositiveState ν.toMeasure) :
    2 * raw ν Y G ≤ (∫ σ, Y σ ^ 2 ∂ν.toMeasure) + pair ν i h G G := by
  have hs := Slide.pair_sq_le hr le_rfl hY hG
  have hp := hG.nonneg hr le_rfl
  have hy := pair_le_square hr hY.1 i h
  have hn : 0 ≤ ∫ σ, Y σ ^ 2 ∂ν.toMeasure := integral_nonneg fun σ => sq_nonneg _
  have hm := hs.trans (mul_le_mul_of_nonneg_right hy hp)
  have ha := Real.abs_le_sqrt hm
  rw [Real.sqrt_mul hn] at ha
  nlinarith only [le_abs_self (raw ν Y G), ha, Real.sq_sqrt hn, Real.sq_sqrt hp,
    sq_nonneg (√(∫ σ, Y σ ^ 2 ∂ν.toMeasure) - √(pair ν i h G G))]

/-- The pairing bound for every bounded test of the near side. -/
theorem test_le (hr : IsReflectionPositiveState ν.toMeasure) (hG : Local (upper i h) G)
    (hX : IsBoundedObservable X) (hd : DependsOn X (lower i h)) :
    2 * raw ν X G ≤ (∫ σ, X σ ^ 2 ∂ν.toMeasure) + pair ν i h G G := by
  refine le_of_forall_pos_le_add fun e he => ?_
  let a := ∫ σ, X σ ^ 2 ∂ν.toMeasure
  let g := ∫ σ, G σ ^ 2 ∂ν.toMeasure
  have ha : 0 ≤ a := integral_nonneg fun σ => sq_nonneg _
  have hg : 0 ≤ g := integral_nonneg fun σ => sq_nonneg _
  let δ := min 1 (e / (g + a + 3))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ * (g + a + 3) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨Y, hY, hl⟩ := local_approx hX hd ν (pow_pos hδ 2)
  have hy := young hG hY hr
  have hXY := hX.sub hY.1
  have i₁ := (hX.mul hG.1).integrable ν
  have i₂ := (hY.1.mul hG.1).integrable ν
  have i₃ := (bounded_sq hG.1).integrable ν
  have i₄ := (bounded_sq hXY).integrable ν
  have i₅ := (bounded_sq hX).integrable ν
  have i₆ := (bounded_sq hY.1).integrable ν
  have i₇ : Integrable (fun σ => δ * G σ ^ 2 + δ⁻¹ * (X - Y) σ ^ 2) ν.toMeasure :=
    (i₃.const_mul _).add (i₄.const_mul _)
  have h₁ : 2 * raw ν X G ≤ 2 * raw ν Y G + (δ * g +
      δ⁻¹ * ∫ σ, (X - Y) σ ^ 2 ∂ν.toMeasure) := by
    unfold raw
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i₃.const_mul _) (i₄.const_mul _),
      ← integral_add (i₂.const_mul _) i₇]
    refine integral_mono (i₁.const_mul _)
      ((i₂.const_mul _).add i₇) fun σ => ?_
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have hq : δ * G σ ^ 2 + δ⁻¹ * (X σ - Y σ) ^ 2 - 2 * ((X σ - Y σ) * G σ) =
        δ⁻¹ * (δ * G σ - (X σ - Y σ)) ^ 2 := by
      field_simp
      ring
    have hp : 0 ≤ δ⁻¹ * (δ * G σ - (X σ - Y σ)) ^ 2 := by positivity
    linarith only [hq, hp]
  have h₂ : (∫ σ, Y σ ^ 2 ∂ν.toMeasure) ≤ (1 + δ) * a +
      (1 + δ⁻¹) * ∫ σ, (X - Y) σ ^ 2 ∂ν.toMeasure := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i₅.const_mul _) (i₄.const_mul _)]
    refine integral_mono i₆ ((i₅.const_mul _).add (i₄.const_mul _)) fun σ => ?_
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have hq : (1 + δ) * X σ ^ 2 + (1 + δ⁻¹) * (X σ - Y σ) ^ 2 - Y σ ^ 2 =
        δ⁻¹ * (δ * X σ + (X σ - Y σ)) ^ 2 := by
      field_simp
      ring
    have hp : 0 ≤ δ⁻¹ * (δ * X σ + (X σ - Y σ)) ^ 2 := by positivity
    linarith only [hq, hp]
  have hl' : (∫ σ, (X - Y) σ ^ 2 ∂ν.toMeasure) ≤ δ ^ 2 := hl.le
  have h₃ : δ⁻¹ * (∫ σ, (X - Y) σ ^ 2 ∂ν.toMeasure) ≤ δ := by
    rw [inv_mul_le_iff₀ hδ, ← sq]
    exact hl'
  have h₄ : δ ^ 2 ≤ δ := by
    rw [sq]
    exact mul_le_of_le_one_left hδ.le (min_le_left _ _)
  change _ ≤ a + _ + e
  linarith only [h₁, h₂, h₃, h₄, hl', hy, hδ']

/-- The part of G seen from the near side is close to Q when the quadratic
expression on the right is small. No conditional expectation is needed. -/
theorem distance_sq (hr : IsReflectionPositiveState ν.toMeasure) (hG : Local (upper i h) G)
    (hQ : IsBoundedObservable Q) (hq : DependsOn Q (lower i h))
    (hX : IsBoundedObservable X) (hd : DependsOn X (lower i h)) :
    (∫ σ, X σ * (G σ - Q σ) ∂ν.toMeasure) ^ 2 ≤ (∫ σ, X σ ^ 2 ∂ν.toMeasure) *
      ((∫ σ, Q σ ^ 2 ∂ν.toMeasure) - 2 * raw ν Q G + pair ν i h G G) := by
  have hb : Integrable (fun σ => X σ * (G σ - Q σ)) ν.toMeasure :=
    (hX.mul (hG.1.sub hQ)).integrable ν
  have hx := (bounded_sq hX).integrable ν
  have hqq := (bounded_sq hQ).integrable ν
  have hqg := (hQ.mul hG.1).integrable ν
  have hqs : Integrable (fun σ => Q σ ^ 2 - 2 * (Q σ * G σ)) ν.toMeasure :=
    hqq.sub (hqg.const_mul 2)
  have hpos (l : ℝ) : 0 ≤ (∫ σ, X σ ^ 2 ∂ν.toMeasure) * (l * l) +
      (-2 * ∫ σ, X σ * (G σ - Q σ) ∂ν.toMeasure) * l +
      ((∫ σ, Q σ ^ 2 ∂ν.toMeasure) - 2 * raw ν Q G + pair ν i h G G) := by
    have hz : IsBoundedObservable (l • X + Q) := (hX.smul l).add hQ
    have ht := test_le hr hG hz fun σ τ he =>
      congrArg₂ (fun a b : ℝ => l * a + b) (hd he) (hq he)
    have hs : Integrable (fun σ => X σ ^ 2 * (l * l) + -2 * (X σ * (G σ - Q σ)) * l)
        ν.toMeasure := (hx.mul_const _).add ((hb.const_mul _).mul_const _)
    have he : (∫ σ, (l • X + Q) σ ^ 2 ∂ν.toMeasure) - 2 * raw ν (l • X + Q) G =
        (∫ σ, X σ ^ 2 ∂ν.toMeasure) * (l * l) +
          (-2 * ∫ σ, X σ * (G σ - Q σ) ∂ν.toMeasure) * l +
          ((∫ σ, Q σ ^ 2 ∂ν.toMeasure) - 2 * raw ν Q G) := by
      unfold raw
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_mul_const, ← integral_mul_const,
        ← integral_sub ((bounded_sq hz).integrable ν) (((hz.mul hG.1).integrable ν).const_mul 2),
        ← integral_sub hqq (hqg.const_mul 2),
        ← integral_add (hx.mul_const _) ((hb.const_mul _).mul_const _),
        ← integral_add hs hqs]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change (l * X σ + Q σ) ^ 2 - 2 * ((l * X σ + Q σ) * G σ) =
        X σ ^ 2 * (l * l) + -2 * (X σ * (G σ - Q σ)) * l + (Q σ ^ 2 - 2 * (Q σ * G σ))
      ring
    linarith only [ht, he]
  have hdisc := discrim_le_zero hpos
  unfold discrim at hdisc
  linarith only [hdisc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer
end
