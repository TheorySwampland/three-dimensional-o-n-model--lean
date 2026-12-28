module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Spatial

/-! The weighted realizations are built on the same letter law.
Observations, finite projections and the posterior step commute
with the maps forgetting the spatial weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Spatial

open Reference Filter Finset
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {w v : ℕ → ℝ} (h : Spatial hk w)

def tests : Tests A h.Space where
  one := h.encode ⟨_,one_mem hk⟩
  word S x := h.encode ⟨_,word_mem hk S x⟩
  split S T hs x := by
    apply h.embed_injective
    rw [map_sum,h.embed_encode]
    simp_rw [h.embed_encode]
    exact (Hilbert.tests q).split S T hs x

def sample : Sample h.tests q where
  embed := h.embed
  one := h.embed_encode _
  word _ _ := h.embed_encode _
  positive := Reverse.positive hk

theorem one : h.embed h.tests.one = (Hilbert.tests q).one := h.embed_encode _

theorem word (S : Finset Site) (x : ↥S → A) :
    h.embed (h.tests.word S x) = (Hilbert.tests q).word S x := h.embed_encode _

theorem expand (S : Finset Site) (a : (↥S → A) → ℝ) :
    h.embed (h.tests.expand S a) = (Hilbert.tests q).expand S a := by
  simp only [Tests.expand,map_sum,map_smul,h.word]

theorem average (S : Finset Site) (x : ↥S → A) (f : h.Space) :
    h.sample.average S x f = (source hk).average S x (h.embed f) := rfl

theorem localize (S : Finset Site) (f : h.Space) :
    h.embed (h.sample.localize S f) = (source hk).localize S (h.embed f) := by
  rw [Sample.localize_apply,Sample.localize_apply,Sample.projection,Sample.projection,h.expand]
  rfl

theorem slice (n : ℕ) (f : h.Space) :
    h.embed (h.sample.slice cubes n f) = (source hk).slice cubes n (h.embed f) := by
  cases n with
  | zero => exact h.localize _ _
  | succ n => rw [Sample.slice,Sample.slice,_root_.sub_apply,map_sub,h.localize,h.localize]; rfl

theorem amount (f : h.Space) :
    h.sample.amount cubes w f = (source hk).amount cubes w (h.embed f) := by
  funext n
  change w n * ‖h.embed (h.sample.slice cubes n f)‖ =
    w n * ‖(source hk).slice cubes n (h.embed f)‖
  rw [h.slice]

theorem layer : h.sample.LayerNorm cubes w := by
  refine ⟨h.weight,fun f => ?_⟩
  obtain ⟨g,rfl⟩ := h.encode.surjective f
  rw [h.amount,h.embed_encode,h.norm_encode]
  exact h.sum g

/-- No boundedness of prediction in the input norm is used. -/
def iterate : h.Space →ₗ[ℝ] h.Space :=
  h.encode.toLinearMap.comp ((action hk).comp h.encode.symm.toLinearMap)

theorem iterate_embed (f : h.Space) : h.embed (h.iterate f) = step hk (h.embed f) := by
  obtain ⟨g,rfl⟩ := h.encode.surjective f
  change h.embed (h.encode (action hk (h.encode.symm (h.encode g)))) = _
  rw [LinearEquiv.symm_apply_apply,h.embed_encode,h.embed_encode]
  rfl

theorem embed_pow (t : ℕ) (f : h.Space) :
    h.embed ((h.iterate ^ t) f) = (step hk ^ t) (h.embed f) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h.iterate_embed,ih]

variable (k : Spatial hk v)

def view : h.Space →ₗ[ℝ] k.Space := k.encode.toLinearMap.comp h.encode.symm.toLinearMap

theorem forget (f : h.Space) : k.embed (h.view k f) = h.embed f :=
  k.embed_encode (h.encode.symm f)

theorem view_one : h.view k h.tests.one = k.tests.one := by
  apply k.embed_injective
  rw [h.forget,h.one,k.one]

theorem view_word (S : Finset Site) (x : ↥S → A) :
    h.view k (h.tests.word S x) = k.tests.word S x := by
  apply k.embed_injective
  rw [h.forget,h.word,k.word]

theorem view_tests : h.tests.map (h.view k) = k.tests := by
  unfold Tests.map
  simp only [h.view_one,h.view_word]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Spatial
