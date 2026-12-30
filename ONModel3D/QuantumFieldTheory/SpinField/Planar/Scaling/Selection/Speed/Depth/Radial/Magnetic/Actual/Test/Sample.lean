module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Space

/-! Every positive letter law realizes the same tests. The embedding
is contractive, and each test has an exact finite expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Filter Reference Meet Meet.Reading Meet.Correction Finset
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]

def tests (A : Type) [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] :
    Reading.Tests A (Space A) where
  one := lift 1 (.of_forall fun n => by ext z; rw [crop_apply]; rfl)
  word S x := lift (Universal.word S x) (crop_word S x)
  split S T h x := by
    apply injective
    rw [map_sum]
    exact Universal.split h x

theorem read_one : read (tests A).one = 1 := rfl

theorem read_word (S : Finset Site) (x : ↥S → A) :
    read ((tests A).word S x) = Universal.word S x := rfl

theorem read_expand (S : Finset Site) (a : (↥S → A) → ℝ) :
    read ((tests A).expand S a) = (Universal.tests A).expand S a := by
  simp only [Tests.expand,map_sum,map_smul,read_word]
  rfl

theorem norm_read (f : Space A) : ‖read f‖ ≤ ‖f‖ :=
  f.val.norm_coe_le_norm 0

def restrict (n : ℕ) (f : Space A) := (read f : (Site → A) → ℝ) ∘ fill (cubes.box n)

def finite (n : ℕ) (f : Space A) := (tests A).expand (cubes.box n) (restrict n f)

theorem read_finite (n : ℕ) (f : Space A) : read (finite n f) = crop n (read f) :=
  read_expand _ _

theorem tail (n : ℕ) (f : Space A) :
    ‖read (f - finite n f)‖ ≤ ‖f‖ / weight n := by
  rw [map_sub,read_finite,le_div_iff₀ (weight_pos n),mul_comm,
    ← norm_smul_of_nonneg (weight_pos n).le]
  change ‖row (f.val 0) (n+1)‖ ≤ _
  rw [← f.property.1 n]
  exact f.val.norm_coe_le_norm _

theorem eventually_finite (f : Space A) : ∀ᶠ n in atTop, finite n f = f := by
  filter_upwards [f.property.2] with n hn
  apply injective
  rw [read_finite,eq_comm,← sub_eq_zero]
  rw [f.property.1 n,row] at hn
  exact (smul_eq_zero.mp hn).resolve_left (weight_pos n).ne'

variable [MeasurableSpace A] [BorelSpace A] {q : Letters A}

def sample (q : Letters A) (hp : ∀ S x, 0 < entries q S x) : Reading.Sample (tests A) q where
  embed := (Universal.sample q hp).embed.comp read
  one := (Universal.sample q hp).one
  word := (Universal.sample q hp).word
  positive := hp

theorem embed_bound (hp : ∀ S x, 0 < entries q S x) (f : Space A) :
    ‖(sample q hp).embed f‖ ≤ ‖read f‖ :=
  ((Universal.sample q hp).embed.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Universal.norm q hp))

theorem norm_embed (hp : ∀ S x, 0 < entries q S x) :
    ‖(sample q hp).embed‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact (embed_bound hp f).trans (norm_read f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
