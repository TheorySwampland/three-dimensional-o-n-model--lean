module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Step

/-!
# End of an exploration

The left and right tests reserve a common nonnegative majorant on
their own full samples. At a stopped root either its residual price
or one of these two reserves pays the full range of the test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω] {V₀ O A V : Finset Site}
    {P : World Ω V₀} {F : Forest O} {n : ℕ} {x y : Ω} {o : ↥O}
    {f W : Ω → ℝ} {C : ℝ}

def multiplier (n : ℕ) : ℝ := Real.exp (decay * n) / 2

theorem multiplier_pos (n : ℕ) : 0 < multiplier n := half_pos (Real.exp_pos _)

def lower (n : ℕ) (f W : Ω → ℝ) (x : Ω) : ℝ := multiplier n * f x - W x
def upper (n : ℕ) (f W : Ω → ℝ) (x : Ω) : ℝ := multiplier n * f x + W x

theorem lower_test (hf : Test f 1) (hW : Test W C) (n : ℕ) :
    Test (lower n f W) (multiplier n + C) := by
  refine ⟨(hf.1.const_mul _).sub hW.1,fun x => (abs_sub _ _).trans (add_le_add ?_ (hW.2 x))⟩
  rw [abs_mul,abs_of_pos (multiplier_pos _)]
  exact mul_le_of_le_one_right (multiplier_pos _).le (hf.2 _)

theorem upper_test (hf : Test f 1) (hW : Test W C) (n : ℕ) :
    Test (upper n f W) (multiplier n + C) := by
  refine ⟨(hf.1.const_mul _).add hW.1,fun x => (abs_add_le _ _).trans (add_le_add ?_ (hW.2 x))⟩
  rw [abs_mul,abs_of_pos (multiplier_pos _)]
  exact mul_le_of_le_one_right (multiplier_pos _).le (hf.2 _)

def Covers (P : World Ω V₀) (O : Finset Site) (n : ℕ) (W : Ω → ℝ) : Prop :=
  ∀ o ∈ O, ∀ S : Finset Site, S.card ≤ n → Animal.Rooted o S →
    ∀ z, Real.exp (2 * ∑ i ∈ S, P.score i z) ≤ W z

theorem value_eq (P : World Ω V₀) (V : Finset Site) (x y : Ω)
    (hf : Test f 1) (hW : Test W C) (n : ℕ) :
    P.value V x y (lower n f W) (upper n f W) =
      multiplier n * (P.mean V x f - P.mean V y f) - P.mean V x W - P.mean V y W := by
  unfold World.value World.mean lower upper
  rw [integral_sub ((hf.integrable _).const_mul _) (hW.integrable _),
    integral_add ((hf.integrable _).const_mul _) (hW.integrable _),
    integral_const_mul,integral_const_mul]
  ring

theorem State.no_candidate (h : State P A n V x y F) (hg : Guard V₀ O A n)
    (hn : ¬∃ o v, F.candidate V o v)
    (hf : Test f 1) (ha : P.toBlocks.uses A f) (hW : Test W C) (hp : ∀ z, 0 ≤ W z) :
    P.value V x y (lower n f W) (upper n f W) ≤ F.weight := by
  have hw (z) : 0 ≤ P.mean V z W := integral_nonneg hp
  rw [value_eq P V x y hf hW n, h.stalled hg hn hf ha, sub_self, mul_zero]
  linarith [hw x, hw y, F.weight_nonneg]

theorem State.stopped (h : State P A n V x y F) (hd : (F o).seen.card = n)
    (hf : Test f 1) (hW : Test W C) (hc : Covers P O n W) :
    P.value V x y (lower n f W) (upper n f W) ≤ F.weight := by
  have hr : Test (fun _ : Ω => (0 : ℝ)) 1 :=
    ⟨measurable_const,fun _ => by norm_num⟩
  have hu := (h.stable o)
  refine le_trans (bulk_block (P := (P.law V x).toMeasure) (Q := (P.law V y).toMeasure)
    (C := F.weight) (D := 0) (lower_test hf hW n) (upper_test hf hW n) hr ?_)
    (by simp)
  filter_upwards [P.stay V x] with z hz
  filter_upwards [P.stay V y] with w hw
  have he := hu.stop hd (hc o o.property _ hu.depth (F o).connected) hz hw
  have hl := mul_le_mul_of_nonneg_left (sub_le_sub (abs_le.mp (hf.2 z)).2
    (abs_le.mp (hf.2 w)).1) (multiplier_pos n).le
  rw [F.split o]
  unfold lower upper
  unfold multiplier at hl ⊢
  linarith [F.rest_nonneg o]

theorem State.compare (h : State P A n V x y F) (hg : Guard V₀ O A n)
    (hf : Test f 1) (ha : P.toBlocks.uses A f)
    (hW : Test W C) (hp : ∀ z, 0 ≤ W z) (hc : Covers P O n W) :
    P.value V x y (lower n f W) (upper n f W) ≤ F.weight := by
  induction V using Finset.strongInductionOn generalizing F x y with
  | _ V ih =>
    by_cases hs : ∃ o v, F.candidate V o v
    · obtain ⟨o,v,hs⟩ := hs
      rcases (h.stable o).depth.eq_or_lt with he|hl
      · exact h.stopped he hf hW hc
      · exact h.step hg (lower_test hf hW n) (upper_test hf hW n) hl hs
          (fun U hu {_ _ _} h' => ih U hu h')
    · exact h.no_candidate hg hs hf ha hW hp

theorem seed_weight (O : Finset Site) :
    Forest.weight (Forest.seed O) = O.card * Real.exp charge := by
  simp [Forest.weight,Forest.seed,Tree.weight,Tree.seed,price]

theorem Guard.compare (hg : Guard V₀ O A n) (P : World Ω V₀)
    (hW : Test W C) (hp : ∀ z, 0 ≤ W z) (hc : Covers P O n W)
    (x y : Ω) (hf : Test f 1) (ha : P.toBlocks.uses A f) :
    P.mean V₀ x f - P.mean V₀ y f ≤
      2 * Real.exp (-(decay * n)) *
        (O.card * Real.exp charge + P.mean V₀ x W + P.mean V₀ y W) := by
  have h := (hg.start P x y).compare hg hf ha hW hp hc
  rw [value_eq P V₀ x y hf hW n,seed_weight] at h
  have hl : multiplier n * (P.mean V₀ x f - P.mean V₀ y f) ≤
      O.card * Real.exp charge + P.mean V₀ x W + P.mean V₀ y W := by linarith
  rw [show 2 * Real.exp (-(decay * n)) = (multiplier n)⁻¹ by
    rw [multiplier,Real.exp_neg,inv_div,div_eq_mul_inv]]
  exact (le_inv_mul_iff₀ (multiplier_pos n)).mpr hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
