module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Row
public import UniqueCFT.Entropy.Planar.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Embed

/-! # The whole plane embeds in every common refinement

After fixing a scale, both the vector and its support may depend on
that scale. The box and digit limits recover the entire plane at
this fixed scale before the outer limit is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra

theorem return_limit (hν : IsFreeBoundaryState betaChi ν) (l : Filter ℕ) (x : Whole ν) :
    Tendsto (fun p => (restrict ν p).adjoint (restrict ν p x)) (mesh l) (𝓝 x) := by
  apply strong_of_total (atom_dense ν)
    (fun p => (restrict ν p).adjoint.comp (restrict ν p)) _ _ x
  · intro p
    refine ((restrict ν p).adjoint.opNorm_comp_le _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (back_bound ν p)).trans (restrict_bound ν p)
  rintro _ ⟨s,z,rfl⟩
  exact atom_return_limit hν l z

abbrev family (ν : ProbabilityMeasure Config) := fun _ : ℕ => Whole ν

def push (ν : ProbabilityMeasure Config) : sections (family ν) →ₗ[ℂ] sections Wave.Layer where
  toFun x := ⟨fun p => restrict ν p (x.val p.1),by
    obtain ⟨C,hC⟩ := x.property
    exact ⟨C,fun p => (((restrict ν p).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν p))).trans (hC p.1)⟩⟩
  map_add' x y := Subtype.ext (funext fun p => map_add (restrict ν p) (x.val p.1) (y.val p.1))
  map_smul' c x := Subtype.ext (funext fun p => map_smul (restrict ν p) c (x.val p.1))

theorem push_apply (x : sections (family ν)) (p : Index) :
    (push ν x).val p = restrict ν p (x.val p.1) := rfl

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)

include hν hv in
theorem inner_push (x y : sections (family ν)) :
    ⟪vector V (push ν x),vector V (push ν y)⟫_ℂ = ⟪vector U x,vector U y⟫_ℂ := by
  apply tendsto_nhds_unique (inner_vector V (push ν x) (push ν y))
  simp only [push_apply]
  refine (assemble (inner_vector U x y)
    (f := fun i p => ⟪restrict ν p (x.val i),restrict ν p (y.val i)⟫_ℂ) ?_).mono_left hv
  intro i
  have he := (tendsto_const_nhds (x := x.val i)).inner (𝕜 := ℂ)
    (return_limit hν (pure i) (y.val i))
  simpa only [ContinuousLinearMap.adjoint_inner_right] using he

include hν hv in
theorem norm_push (x : sections (family ν)) : ‖vector V (push ν x)‖ = ‖vector U x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_push hν hv,← norm_eq_sqrt_re_inner]

def embed (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U) :
    Ultra.Space U (family ν) →ₗᵢ[ℂ] Ultra.Space V Wave.Layer :=
  Ultra.embed U V (push ν) (norm_push hν hv)

theorem embed_vector (x : sections (family ν)) :
    embed hν hv (vector U x) = vector V (push ν x) :=
  Ultra.embed_apply U V (push ν) (norm_push hν hv) x

def vacuum (ν : ProbabilityMeasure Config) : sections (family ν) :=
  ⟨fun _ => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure,
    1,fun _ => (UniqueCFT.Entropy.Planar.norm_vacuum _ _).le⟩

theorem embed_vacuum :
    embed hν hv (vector U (vacuum ν)) = vector V Wave.state := by
  rw [embed_vector]
  apply vector_of_row_error hv
  intro i
  let x : Row (∅ : Finset Bit) := fun _ => false
  have hx : ∀ j, (vacuum ν).val j = atom ν x :=
    fun _ => Subtype.ext (atom_empty ν x).symm
  refine (atom_limit hν (pure i) x).congr fun p => ?_
  rw [push_apply,hx,sampleAtom_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
