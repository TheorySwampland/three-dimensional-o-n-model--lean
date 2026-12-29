module

public import UniqueCFT.Entropy.Pulse.FlatSeam
public import UniqueCFT.Geometry.Pulse.FlatFace
public import UniqueCFT.Entropy.Planar.Face

/-! Interior tests on a single flat face in its own inertial frame. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Metric UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H}

private theorem patch_eq (hh : HorizontalRemoval N) (g : Slice) (I : Finset Flat)
    (a : Flat) (F : Point ≃ₜ Point) (u : Motion H)
    (hc : ∀ U : Set Point, IsOpen U → N.alg (F '' U) = conjugate u (N.alg U))
    (hf : F '' range plane = a.graph) {V : Set Point} (ho : IsOpen V) :
    N.alg (Flat.patch g I a V F) = N.alg (F '' develop (Flat.window g I a V F)) := by
  apply le_antisymm (N.mono inter_subset_left)
  rw [hc _ (isOpen_develop (Flat.window_open g I a _ ho)),conjugate_le]
  apply hh 0 _ _ (Flat.window_open g I a _ ho)
  intro z hz _
  have hP := Flat.region_mem_patch hf (hf ▸ mem_image_of_mem F (mem_range_self z)) hz
  have hloc := N.mem_localRegion_of_open _ (Flat.patch_open g I a F ho) le_rfl hP
  obtain ⟨r,hr,hle⟩ := N.localRegion_develop _ F.continuous hloc
  rw [hc _ (isOpen_develop isOpen_ball),conjugate_le] at hle
  refine (N.localRegion_iff _ (isOpen_develop isOpen_ball)).mpr hle ?_
  change z ∈ plane ⁻¹' develop (ball z r)
  rw [plane_develop]
  exact mem_ball_self hr

/-- A flat face can be approximated by matrices in a bounded open
neighborhood in its own inertial frame. -/
theorem patch_matrix (hm : PlanarLocal (planeNet N)) (hh : HorizontalRemoval N)
    (g : Slice) (I : Finset Flat) (a : Flat) (F : Point ≃ₜ Point) (u : Motion H)
    (hc : ∀ U : Set Point, IsOpen U → N.alg (F '' U) = conjugate u (N.alg U))
    (hf : F '' range plane = a.graph) {V : Set Point} (ho : IsOpen V) (hk : IsCompact (closure V)) :
    Approximable (N.alg (Flat.patch g I a V F)) := by
  rw [patch_eq hh g I a F u hc hf ho]
  exact approximable_frame hm u (fun U hu => (hc U hu).symm)
    (Flat.window_open g I a _ ho) (Flat.window_bounded g I a _ hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
