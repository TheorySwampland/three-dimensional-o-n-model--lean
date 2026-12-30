module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Cone

/-! Powers of a field under the polar conjugation of a disk. Writing the
field in units of the radius moves its test into the unit diamond. The
inversion there sends its support to the reflected region in the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open Disk (cone cone_scale value letters rescaled_value stretch stretch_inside Inverted)
open Projection (Inside)
open Projection.Entire (iterate vector state)
open Projection.Inversion (point region window window_inside)
open UniqueCFT.Diamond (minkowski minkowski_diag_smul)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion Flow)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : JointField 2 E (Fin 2)} {J : E →ₗᵢ[ℂ] H} {C : Conjugation H} {l : Flow (Motion H)}
    {Δ : ℝ} {s : ℝ}

/-- A constant word is the corresponding power. -/
private theorem value_replicate (A : JointField 2 E (Fin 2)) (i : Fin 2) (f : RealTest) (n : ℕ) :
    value A (List.replicate n (i,f)) = (power A i f n).val := by
  have h := iterate_power (A := A) (P := univ) (i,⟨f,mem_univ _⟩) n
  simp only [iterate,vector,state,Projection.Entire.word,List.append_nil,List.map_replicate] at h
  rw [value, letters, List.map_replicate]
  exact h

private theorem stretch_inverse (Δ : ℝ) (hs : 0 < s) (f : RealTest) :
    stretch Δ (inv_pos.mpr hs) (stretch Δ hs f) = f := by
  ext x
  rw [Disk.stretch_apply,Disk.stretch_apply,smul_inv_smul₀ hs.ne',Real.inv_rpow hs.le,
    inv_inv,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hs _).ne']

/-- Restrict the geometric action on words of every double cone to powers
of one field. The resulting test is independent of the power. -/
theorem turns_of_mirrors
    (hm : ∀ {s : ℝ} (hs : 0 < s) {v w : Disk.Reading}, Inverted Δ v w →
      l (2 * Real.log s) (C.act (J (value (Disk.unit Δ hs A) v))) =
        J (value (Disk.unit Δ hs A) w)) : Turns A J C l := by
  intro s hs i f hf hneg
  let u := stretch Δ hs f
  have hu : Inside ((fun x => s • x) ⁻¹' tsupport ⇑f) u :=
    stretch_inside Δ hs (fun _ hx => hx) ⟨hf.1,Subset.rfl⟩
  have hi : Inside region u := by
    refine ⟨hu.1,fun x hx => ?_⟩
    have h := (cone_scale hs).mpr (hf.2 (hu.2 hx))
    rwa [inv_smul_smul₀ hs.ne'] at h
  have hn (x : Point 2) (hx : x ∈ tsupport ⇑u) : minkowski x x < 0 := by
    have h := hneg _ (hu.2 hx)
    rw [minkowski_diag_smul] at h
    exact neg_of_mul_neg_right h (sq_nonneg _)
  let v := window false Δ hi fun x hx => (hn x hx).ne
  have hv : Inside (point false '' tsupport ⇑u) v :=
    window_inside false Δ hi (fun x hx => (hn x hx).ne) fun x hx => ⟨x,hx,rfl⟩
  let g := stretch Δ (inv_pos.mpr hs) v
  have hg : Inside ((fun x => s ^ 2 • point false x) '' tsupport ⇑f) g := by
    refine stretch_inside Δ (inv_pos.mpr hs) ?_ hv
    rintro x ⟨y,hy,he⟩
    refine ⟨s • y,hu.2 hy,?_⟩
    dsimp only
    rw [point_scale,he,sq,mul_smul,smul_inv_smul₀ hs.ne',smul_inv_smul₀ hs.ne']
  refine ⟨g,hg.1,hg.2,fun n => ?_⟩
  have hvw : Inverted Δ (List.replicate n (i,u)) (List.replicate n (i,v)) := by
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ]
      exact .cons ⟨rfl,hi,hn,rfl⟩ ih
  have h := hm hs hvw
  simp only [Disk.unit,rescaled_value,List.map_replicate] at h
  simp only [u,stretch_inverse Δ hs,value_replicate] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
