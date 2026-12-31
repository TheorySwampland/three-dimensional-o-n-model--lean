module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Tilt
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Power
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Result

/-! At each point of the real source segment, use the transverse pairs
before adding the wall. The wall strength and the number of wall sites
are both polynomial in the same scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare

open Filter ExternalField
open LeeYang (mean bias)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}

variable {M n r : ℕ} {K : Type} [Fintype K] {J : K → ↥(box r) → ℝ}

def Tilted (β : ℝ) (a : Fin N) (S : Finset Site) (b w : Profile N)
    (J : K → ↥(box r) → ℝ) (n M : ℕ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : ↥(box r), x.val ∈ S → ∀ y ∈ Wire.face r,
    Wire.pair (Wire.action β a (box r) (w + t • b) J) a x y ≤ 1/(n:ℝ)^M

theorem effect (hβ : 0 ≤ β) (haj : a ≠ j)
    (hs : ∀ x ∉ S, b x = 0) (ha : ∀ x, b x a = 0) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ n^8 →
      ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r w J → Tilted β a S b w J n M →
      |mean (Clamp.action β a j n r w J) (fun σ => Real.exp (source (box r) b 0 σ)) -
        mean (Wire.action β a (box r) w J) (fun σ => Real.exp (source (box r) b 0 σ))| ≤
        Real.exp (weight S b) * (weight S b * (1/(n:ℝ))) := by
  obtain ⟨M,hM⟩ := Wall.power 200 1
  refine ⟨M,?_⟩
  filter_upwards [hM,eventually_ge_atTop 2] with n hn hn' r hr K _ w J hw he
  refine increment hs (Clamp.continuous_action ..) (Auxiliary.wire_continuous ..)
    (by positivity) ?_
  intro t ht x hx i
  have hempty (x : Site) : (w + t • b) x a = 0 := by
    simp [hw.empty,ha]
  have hu := Auxiliary.bound hβ hempty hw.nonneg
  have hz := Auxiliary.mean_zero hβ hempty hw.nonneg x
  have hpow : |(n:ℝ)^200| ≤ (n:ℝ)^200 := le_of_eq (abs_of_nonneg (by positivity))
  have h₁ := (hn hu (Auxiliary.wire_continuous ..) haj (Transfer.face_card hn' hr)
    hpow hz (he t ht x hx)).2 i
  rw [← clamp_tilt,← tilt]
  rw [pow_one] at h₁
  exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare
end
