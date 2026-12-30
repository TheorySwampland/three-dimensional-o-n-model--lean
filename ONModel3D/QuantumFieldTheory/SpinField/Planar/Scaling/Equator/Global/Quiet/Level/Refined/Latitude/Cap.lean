module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The short-end and two polar contributions from relative entropy
in the latitude identity. The disk readings are bounded on the patch
by a single outer reading, without any continuity assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner (Rotations Polar)
open Corner.Shape (outer)
open Corner.Mix (Admissible)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T c : ℝ} {η : ℝ × ℝ → ℝ}

open Corner.Average (OrderedLayer Window avg)
open MeasureTheory
open UniqueCFT.Entropy.Sweep (orientation)

variable {K B : ℝ} {f : C(Circle, ℝ)}
open Loop (Weight)

open Loop (latitude)
open Corner (disk)

def caps (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (disk G x (z.1-z.2) + disk G x (z.1+z.2))*η z

private theorem weighted_disk (p : Polar G x) (hw : Weight η) (hs : tsupport η ⊆ patch)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) (hc : ∀ z ∈ patch, u z ∈ Icc (2/5) (11/5)) :
    Integrable fun z => η z * disk G x (u z) := by
  have w : Corner.Shape.Zone (2/5) (11/5) :=
    ⟨by norm_num,by norm_num,by linarith only [pi_gt_three]⟩
  have ha : Admissible (outer G (11/5)) x G.vacuum :=
    p.finite _ (Corner.Shape.radius_pos (w.inside (right_mem_Icc.mpr w.lt.le)))
  let F r := Corner.Shape.value G x (2/5) (11/5) r 0
  have hf := (w.ordered p.vacuum ha).rising 0
  have hi : Integrable (fun z => η z * F (u z)) := by
    refine Read.weighted (C := Corner.Mix.reading (outer G (11/5)) x G.vacuum) hw hs (hf.mono.measurable.comp (hu.comp measurable_subtypeVal))
      (.of_forall fun _ _ => ?_)
    exact (abs_of_nonneg (hf.nonneg _)).le.trans (hf.bound _)
  refine hi.congr (.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ tsupport η
  · exact congrArg (η z * ·) (Corner.Shape.value_zero w (hc z (hs hz)) G p.unit)
  rw [image_eq_zero_of_notMem_tsupport hz,zero_mul,zero_mul]

theorem caps_integrable (p : Polar G x) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Integrable (caps G x η) := by
  have hi := weighted_disk p hw hs (measurable_fst.sub measurable_snd)
    (fun _ hz => Loop.cap_mem hz (by simp))
  have hj := weighted_disk p hw hs (measurable_fst.add measurable_snd)
    (fun _ hz => Loop.cap_mem hz (by simp))
  exact (hi.add hj).congr (.of_forall fun _ => by simp only [caps,Pi.add_apply,Pi.sub_apply]; ring)

theorem latitude_disk (p : Polar G x) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Integrable (latitude η (disk G x)) ∧
      (∫ z, latitude η (disk G x) z) = (∫ z, caps G x η z) + ∫ z, radial G x η z := by
  have hi := caps_integrable p hw hs
  have hj := radial_integrable p hw hs
  exact ⟨hi.add hj,integral_add hi hj⟩

/-- The two caps and the short-end correction on a finite mesh. -/
def relativeTable (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  (∫ z, caps G x η z) + secant G x η (Loop.arc n)

theorem relative_limit [TopologicalSpace.SeparableSpace H] (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (q : Seamless (planeNet G.net)) (hw : Weight η) (hs : tsupport η ⊆ patch) :
    Tendsto (fun j : ℕ => relativeTable G (ξ T) η (2^j))
      atTop (𝓝 (∫ z, latitude η (disk G (ξ T)) z)) := by
  rw [(latitude_disk p hw hs).2]
  exact ((secant_limit p hg q hw hs).comp
    (Loop.arc_tendsto.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))))).const_add _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
