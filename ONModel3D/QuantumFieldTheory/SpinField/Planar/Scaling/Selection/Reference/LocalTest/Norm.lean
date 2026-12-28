module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Space

/-! Read the full spatial test space through its weighted square-integrable layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable (hk : K.push q = q) (m : ℕ)

theorem injective : Function.Injective (pack hk m) := by
  intro f g he
  apply sub_eq_zero.mp
  have hu := lower m (f-g)
  rw [map_sub,he,sub_self,norm_zero] at hu
  exact Subtype.ext (norm_le_zero_iff.mp hu)

abbrev Space := ↥(pack hk m).range

def encode : rapid hk ≃ₗ[ℝ] Space hk m :=
  LinearEquiv.ofInjective (pack hk m) (injective hk m)

def embed : Space hk m →L[ℝ] Hilbert q :=
  ((rapid hk).subtype.comp (encode hk m).symm.toLinearMap).mkContinuous 1 (by
    intro x
    obtain ⟨f,rfl⟩ := (encode hk m).surjective x
    rw [one_mul]
    change ‖((encode hk m).symm (encode hk m f)).val‖ ≤ _
    rw [LinearEquiv.symm_apply_apply]
    exact lower m f)

theorem embed_encode (f : rapid hk) : embed hk m (encode hk m f) = f.val :=
  congrArg Subtype.val ((encode hk m).symm_apply_apply f)

theorem embed_injective : Function.Injective (embed hk m) := by
  intro x y he
  exact (encode hk m).symm.injective (Subtype.ext he)

theorem sum_embed (f : Space hk m) :
    HasSum ((source hk).amount cubes (stageWeight m) (embed hk m f)) ‖f‖ := by
  obtain ⟨g,rfl⟩ := (encode hk m).surjective f
  rw [embed_encode]
  exact sum m g

variable {hk} (e : Estimates hk)

def tests : Tests A (Space hk m) where
  one := encode hk m ⟨_,core_le e (one_mem hk)⟩
  word S x := encode hk m ⟨_,core_le e (word_mem hk S x)⟩
  split S T hs x := by
    apply embed_injective hk m
    rw [map_sum,embed_encode]
    simp_rw [embed_encode]
    exact (Hilbert.tests q).split S T hs x

def sample : Sample (tests m e) q where
  embed := embed hk m
  one := embed_encode _ _ _
  word _ _ := embed_encode _ _ _
  positive := Reverse.positive hk

theorem localize (S : Finset Site) (f : Space hk m) :
    (sample m e).embed ((sample m e).localize S f) =
      (source hk).localize S ((sample m e).embed f) := by
  simp only [Sample.localize_apply,Sample.projection,Tests.expand,map_sum,map_smul,Sample.word]
  rfl

theorem layer : (sample m e).LayerNorm cubes (stageWeight m) := by
  refine ⟨weight_one m,fun f => (sum_embed hk m f).congr_fun fun n => ?_⟩
  change stageWeight m n * ‖(sample m e).embed ((sample m e).slice cubes n f)‖ =
    stageWeight m n * ‖(source hk).slice cubes n ((sample m e).embed f)‖
  cases n with
  | zero => rw [Sample.slice,Sample.slice,localize]
  | succ n => rw [Sample.slice,Sample.slice,_root_.sub_apply,map_sub,localize,localize]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
