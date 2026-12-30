module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Embed
public import UniqueCFT.Entropy.WordCompression

/-! A finite direct sum of physical vectors is realized by the
ultraproduct of the same finite sums. The construction preserves each
coordinate, including the selected pure auxiliary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology InnerProductSpace

variable {ι α : Type*} [Fintype α] [DecidableEq α]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    {U : Ultrafilter ι} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def putSection (a : α) : Ultra.sections E →ₗ[ℂ] Ultra.sections (fun i => Space α (E i)) where
  toFun X := ⟨fun i => put a (X.val i),by
    obtain ⟨C,hC⟩ := X.property
    exact ⟨C,fun i => (put_norm a _).trans_le (hC i)⟩⟩
  map_add' X Y := Subtype.ext (funext fun i => map_add (put a) (X.val i) (Y.val i))
  map_smul' c X := Subtype.ext (funext fun i => map_smul (put a) c (X.val i))

def component (Y : Ultra.sections (fun i => Space α (E i))) (a : α) : Ultra.sections E :=
  ⟨fun i => Y.val i a,by
    obtain ⟨C,hC⟩ := Y.property
    exact ⟨C,fun i => (PiLp.norm_apply_le (Y.val i) a).trans (hC i)⟩⟩

theorem norm_putSection (U : Ultrafilter ι) (a : α) (X : Ultra.sections E) :
    ‖Ultra.vector U (putSection a X)‖ = ‖Ultra.vector U X‖ :=
  tendsto_nhds_unique (Ultra.norm_vector U _) ((Ultra.norm_vector U X).congr
    fun i => (put_norm a (X.val i)).symm)

def putVector (U : Ultrafilter ι) (a : α) :
    Ultra.Space U E →ₗᵢ[ℂ] Ultra.Space U (fun i => Space α (E i)) :=
  Ultra.embed U U (putSection a) (norm_putSection U a)

theorem putVector_vector (U : Ultrafilter ι) (a : α) (X : Ultra.sections E) :
    putVector U a (Ultra.vector U X) = Ultra.vector U (putSection a X) :=
  Ultra.embed_apply U U _ _ X

variable {n : ι → ℕ} (hn : Tendsto n U atTop)

include hn in
theorem inner_putVector (a b : α) (x y : Ultra.Space U E) :
    ⟪putVector U a x,putVector U b y⟫_ℂ = if a = b then ⟪x,y⟫_ℂ else 0 := by
  obtain ⟨X,rfl⟩ := Ultra.vector_surjective U hn x
  obtain ⟨Y,rfl⟩ := Ultra.vector_surjective U hn y
  rw [putVector_vector,putVector_vector]
  refine tendsto_nhds_unique (Ultra.inner_vector U _ _) ?_
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    refine (Ultra.inner_vector U X Y).congr fun i => ?_
    exact ((putIso a).inner_map_map (X.val i) (Y.val i)).symm
  rw [ite_eq_right h]
  refine tendsto_const_nhds.congr fun i => ?_
  change 0 = ⟪put a (X.val i),put b (Y.val i)⟫_ℂ
  rw [inner_put_left,put_apply,ite_eq_right h,inner_zero_right]

def amplify (α : Type*) [Fintype α] [DecidableEq α]
    (hn : Tendsto n U atTop) (J : H →ₗᵢ[ℂ] Ultra.Space U E) :
    Space α H →ₗᵢ[ℂ] Ultra.Space U (fun i => Space α (E i)) where
  toFun x := ∑ a, putVector U a (J (x a))
  map_add' x y := by simp [map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
  norm_map' x := by
    change ‖∑ a, putVector U a (J (x a))‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) x,PiLp.inner_apply,sum_inner]
    simp only [inner_sum,inner_putVector hn,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      J.inner_map_map]

theorem amplify_apply (J : H →ₗᵢ[ℂ] Ultra.Space U E) (x : Space α H) :
    amplify α hn J x = ∑ a, putVector U a (J (x a)) := rfl

theorem amplify_put (J : H →ₗᵢ[ℂ] Ultra.Space U E) (a : α) (x : H) :
    amplify α hn J (put a x) = putVector U a (J x) := by
  rw [amplify_apply,Finset.sum_eq_single a]
  · rw [put_apply,ite_eq_left rfl]
  · intro b _ hb
    rw [put_apply,ite_eq_right hb,map_zero,map_zero]
  simp

theorem realize_component {J : H →ₗᵢ[ℂ] Ultra.Space U E} {x : Space α H}
    {Y : Ultra.sections (fun i => Space α (E i))}
    (hY : Ultra.vector U Y = amplify α hn J x) (a : α) :
    Ultra.vector U (component Y a) = J (x a) := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨Z,rfl⟩ := Ultra.vector_surjective U hn z
  have he := Ultra.inner_vector U (putSection a Z) Y
  rw [← putVector_vector,hY,amplify_apply] at he
  simp only [inner_sum,inner_putVector hn,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at he
  refine tendsto_nhds_unique (Ultra.inner_vector U Z (component Y a)) (he.congr fun i => ?_)
  exact inner_put_left a (Z.val i) (Y.val i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
