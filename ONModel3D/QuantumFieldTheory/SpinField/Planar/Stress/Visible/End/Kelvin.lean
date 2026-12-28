module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral

/-! Inversion of compactly supported real windows away from the pole.
The linear action is used only on its prescribed domain, where it is
determined pointwise and is an involution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open FirstZero.Ball (Acts exists_action)

def kelvin (Δ : ℝ) : RealTest →ₗ[ℝ] RealTest := Classical.choose (exists_action Δ)

theorem kelvin_acts (Δ : ℝ) : Acts Δ (kelvin Δ) := Classical.choose_spec (exists_action Δ)

def Block.good (a : Block) : Prop := ∀ i, UniqueCFT.Kelvin.Good (a.f i)

def Block.invert (a : Block) (Δ : ℝ) : Block := a.map (kelvin Δ)

theorem Block.good_of {a : Block} (hc : a.compact) (ho : a.off) : a.good :=
  fun i => ⟨hc i, ho i⟩

theorem Block.good.compact {a : Block} (ha : a.good) : a.compact := fun i => (ha i).1

theorem Block.good.off {a : Block} (ha : a.good) : a.off := fun i => (ha i).2

theorem Block.good.invert {a : Block} (ha : a.good) (Δ : ℝ) : (a.invert Δ).good :=
  fun i => (kelvin_acts Δ).good (ha i)

theorem Block.invert_twice {a : Block} (ha : a.good) (Δ : ℝ) :
    (a.invert Δ).invert Δ = a := by
  have he : kelvin Δ ∘ (kelvin Δ ∘ a.f) = a.f :=
    funext fun i => (kelvin_acts Δ).twice (ha i)
  simp only [invert, map, he]

theorem Block.invert_law (hc : ConformalLaw μ Δ) {a : Block} (ha : a.good) :
    SameLaw μ a.tests (a.invert Δ).tests := by
  obtain ⟨g, hg, hw⟩ := (hc a.n a.tests
    (Block.tests_compact ha.compact)).2 (Block.tests_off ha.off)
  have he : (a.invert Δ).tests = g := by
    funext i
    apply SchwartzMap.ext
    intro x
    by_cases hx : x = 0
    · subst x
      rw [(hw i).1]
      exact image_eq_zero_of_notMem_tsupport (Block.tests_off (ha.invert Δ).off i)
    rw [(hw i).2 x hx]
    change kelvin Δ (a.f i) x • EuclideanSpace.single (a.l i) (1:ℝ) =
      radius x ^ (2 * Δ - 6) •
        (a.f i (UniqueCFT.Kelvin.inv x) • EuclideanSpace.single (a.l i) (1:ℝ))
    rw [kelvin_acts Δ _ (ha i), mul_smul]
    rfl
  rw [he]
  exact hg

theorem Word.good (a : Word) : a.block.good := Block.good_of a.compact a.off

def Table.good (A : Table ι) : Prop := ∀ i, (A.term i).good

def Table.invert (A : Table ι) (Δ : ℝ) : Table ι := A.map (kelvin Δ)

theorem Table.good.compact {A : Table ι} (ha : A.good) : A.compact :=
  fun i => (ha i).compact

theorem Table.good.off {A : Table ι} (ha : A.good) : A.off :=
  fun i => (ha i).off

theorem Table.good.invert {A : Table ι} (ha : A.good) (Δ : ℝ) : (A.invert Δ).good :=
  fun i => (ha i).invert Δ

theorem Table.good.join {A : Table ι} {B : Table κ} (ha : A.good) (hb : B.good) :
    (A.join B).good :=
  fun i => Block.good_of ((ha.compact.join hb.compact) i) ((ha.off.join hb.off) i)

theorem Table.invert_twice {A : Table ι} (ha : A.good) (Δ : ℝ) :
    (A.invert Δ).invert Δ = A := by
  have he : (fun i => ((A.term i).invert Δ).invert Δ) = A.term :=
    funext fun i => Block.invert_twice (ha i) Δ
  change Table.mk _ A.coeff = A
  exact congrArg (fun f => Table.mk f A.coeff) he

theorem Table.ofWords_good (w : ι → Word) (c : ι → ℝ) : (Table.ofWords w c).good :=
  fun i => (w i).good

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
