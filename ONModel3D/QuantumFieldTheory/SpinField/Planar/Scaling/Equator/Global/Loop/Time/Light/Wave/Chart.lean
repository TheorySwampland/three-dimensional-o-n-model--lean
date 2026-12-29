module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator

/-! Local coordinates need only be available once both patches fit in
the finite plane. A change of coordinates on those rows induces a unitary
between the two completed spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Filter Ultra

variable {ι : Type*}

structure Chart (U : Ultrafilter ι) (E F : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, InnerProductSpace ℂ (F i)] where
  good : ι → Prop
  large : ∀ᶠ i in U, good i
  iso : ∀ i, good i → E i ≃ₗᵢ[ℂ] F i

namespace Chart

variable {U : Ultrafilter ι} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, InnerProductSpace ℂ (F i)]
    (c : Chart U E F)

def reverse : Chart U F E :=
  ⟨c.good, c.large, fun i hi => (c.iso i hi).symm⟩

open Classical in
def row (i : ι) : E i →L[ℂ] F i :=
  if hi : c.good i then (c.iso i hi : E i →L[ℂ] F i) else 0

theorem row_apply {i : ι} (hi : c.good i) (x : E i) :
    c.row i x = c.iso i hi x := by
  simp [row, hi]

theorem row_le (i : ι) (x : E i) : ‖c.row i x‖ ≤ ‖x‖ := by
  by_cases hi : c.good i
  · rw [c.row_apply hi, LinearIsometryEquiv.norm_map]
  · simp [row, hi]

def push : sections E →ₗ[ℂ] sections F where
  toFun x := ⟨fun i => c.row i (x.val i), by
    obtain ⟨C,hC⟩ := x.property
    exact ⟨C, fun i => (c.row_le i _).trans (hC i)⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

theorem push_apply (x : sections E) {i : ι} (hi : c.good i) :
    (c.push x).val i = c.iso i hi (x.val i) := c.row_apply hi _

theorem norm_push (x : sections E) : ‖vector U (c.push x)‖ = ‖vector U x‖ := by
  apply tendsto_nhds_unique_of_eventuallyEq (norm_vector U _) (norm_vector U _)
  filter_upwards [c.large] with i hi
  rw [c.push_apply x hi, LinearIsometryEquiv.norm_map]

def embed : Ultra.Space U E →ₗᵢ[ℂ] Ultra.Space U F :=
  ((vector U).comp c.push).extendOfIsometry (dense_vector U) c.norm_push

theorem embed_vector (x : sections E) :
    c.embed (vector U x) = vector U (c.push x) :=
  LinearMap.extendOfIsometry_eq _ _ _ _

theorem onto : Function.Surjective c.embed := by
  intro y
  refine ⟨c.reverse.embed y, ?_⟩
  refine (dense_vector U).induction_on (p := fun z => c.embed (c.reverse.embed z) = z) y
    (isClosed_eq (c.embed.continuous.comp c.reverse.embed.continuous) continuous_id) ?_
  intro x
  rw [embed_vector, embed_vector]
  apply vector_eq
  filter_upwards [c.large] with i hi
  rw [c.push_apply _ hi, c.reverse.push_apply _ hi]
  exact (c.iso i hi).apply_symm_apply _

def unitary : Ultra.Space U E ≃ₗᵢ[ℂ] Ultra.Space U F :=
  LinearIsometryEquiv.ofSurjective c.embed c.onto

theorem unitary_vector (x : sections E) :
    c.unitary (vector U x) = vector U (c.push x) := c.embed_vector x

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
