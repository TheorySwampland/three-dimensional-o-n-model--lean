module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Change
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Ferromagnet.Result

/-! The empty-axis sign law gives nonnegative transverse products after
multiplication by a nonnegative function of the other components. Apply
this to the deficit of the tilt from its uniform upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare

open Filter ExternalField
open LeeYang (mean bias)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}
open FixedCenter.Large.Sign (flip)

variable {K : Type} [Fintype K] {J : K → ↥Λ → ℝ}

theorem pair_tilt (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k x, 0 ≤ J k x)
    (hs : ∀ x ∉ S, b x = 0) (ha : ∀ x, b x a = 0) {t δ : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ δ) {x y : ↥Λ}
    (hu : Wire.pair (Wire.action β a Λ w J) a x y ≤ δ) :
    Wire.pair (Wire.action β a Λ (w + t • b) J) a x y ≤ factor S b * δ := by
  let φ (σ : Pattern N Λ) := Real.exp (weight S b) - Real.exp (t * source Λ b 0 σ)
  have hc : Continuous φ :=
    continuous_const.sub (continuous_const.mul (Mixed.continuous_source _ _ _)).rexp
  have hp (σ) : 0 ≤ φ σ := by
    refine sub_nonneg.mpr (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_))
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (source_bound hs σ)
  have hi (s : ↥Λ → ℤˣ) (σ : Pattern N Λ) : φ (flip a s σ) = φ σ := by
    unfold φ
    rw [source_flip ha]
  rw [tilt,Wire.pair]
  refine tilt_bound (Auxiliary.wire_continuous ..) hs ht
    ((Mixed.continuous_component x a).fun_mul (Mixed.continuous_component y a)) hd hu ?_
  simpa only [mul_assoc,φ] using Ferromagnet.mean_nonneg hβ hw hJ hc hp hi x y

theorem segment (hβ : 0 ≤ β) (hp : Transfer.Pairs β a j h)
    (hs : ∀ x ∉ S, b x = 0) (ha : ∀ x, b x a = 0) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2*n ≤ r → r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
        Wire.Data β a j h r w J → Tilted β a S b w J n M := by
  filter_upwards [hp (M+1),near_support (S := S),eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (factor S b)]
    with n hn hx hn' he r hr hr' K _ w J hw t ht x hs' y hy
  have hu := hn r (by omega) hr' K w J hw x (hx r hr _ hs') y hy
  exact (pair_tilt hβ hw.empty hw.nonneg hs ha ht (by positivity) hu).trans (absorb hn' he)

theorem wall_change (hβ : 0 ≤ β) (haj : a ≠ j) (hp : Transfer.Pairs β a j h)
    (hs : ∀ x ∉ S, b x = 0) (ha : ∀ x, b x a = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2*n ≤ r → r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
        Wire.Data β a j h r w J →
        |mean (Clamp.action β a j n r w J) (fun σ => Real.exp (source (box r) b 0 σ)) -
          mean (Wire.action β a (box r) w J) (fun σ => Real.exp (source (box r) b 0 σ))| ≤
          Real.exp (weight S b) * (weight S b * (1/(n:ℝ))) := by
  obtain ⟨M,hm⟩ := effect (h := h) hβ haj hs ha
  filter_upwards [hm,segment hβ hp hs ha M] with n hn ht r hr hr' K _ w J hw
  exact hn _ hr' _ _ _ hw (ht _ hr hr' _ _ _ hw)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare
end
