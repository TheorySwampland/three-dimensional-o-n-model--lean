module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Mesh

/-! On a common chart, each conditional charge and the quarter-pair
charge are exactly represented by the finite rotation average. No
matching of different partitions is required for this assertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Corner (Rotations rotateSphere)
open Corner.Shape (reading_fixed)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x Ω : H}
    {z : ℝ × ℝ} {T : ℝ}

open Refined.Cell (Resolves envelope)
open MeasureTheory

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {g : Finset (Finset ι) → ℝ}

theorem crossed_pair (hκ : κ ∈ Ioo (1:ℝ) 2) (j : Pair n) :
    Crossed (left j κ) (right j κ) := by
  obtain ⟨a,b,h₁⟩ := arc_left j
  obtain ⟨c,d,h₂⟩ := arc_right j
  rw [h₁,h₂]
  exact crossed hκ ..

private theorem preserve (U : Motion H) (hx : ‖x‖ = 1) (hu : U x = x)
    {P Q : VonNeumannAlgebra H} (hf : FiniteInfo x (conjugate U P) (conjugate U Q)) :
    FiniteInfo x P Q := by
  refine Integrable.congr hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he := resolvent_conjugate U hx P Q ht
  rw [hu] at he
  exact congrArg (fun y => y - 1/(1+t)) he

variable [TopologicalSpace.SeparableSpace H]

theorem Mesh.average_corner (m : Mesh M x Ω κ a D g)
    (hn : 0 < n) (hc : Clear n a) (hd : Displays κ n D) (he : ExactAt M κ n)
    (hs : Stable M x Ω) (j : Pair n) :
    Form.corner M (left j κ) (right j κ) x Ω =
      Reading.corner (average n (value M x Ω κ a D g)) (left j κ) (right j κ) := by
  have hw := crossed_pair m.ratio j
  refine Reading.average_corner hn (fun i hi => ?_)
  let k : Position n := (⟨i,hi⟩,j)
  have ht := hs.corner m.chart.net hw m.tested.unit m.tested.base.vacuum.unit (angle n i)
  refine ht.trans (m.corner (hd.start k) (hd.finish k) (roll_crossed _ hw) (he.pair k)
    ?_ (hc.gap m.ratio k))
  exact union_subset ((arc_start k).family.inside κ m.ratio)
    ((arc_finish k).family.inside κ m.ratio)

theorem Mesh.average_joint (m : Mesh M x Ω κ a D g)
    (hn : 0 < n) (hc : Clear n a) (hd : Displays κ n D) (he : ExactAt M κ n)
    (hs : Stable M x Ω) :
    Form.joint (M (north κ)) (M (south κ)) x Ω - mutualInfo Ω (M (north κ)) (M (south κ)) =
      Reading.joint (average n (value M x Ω κ a D g)) (north κ) (south κ) := by
  have hw : Crossed (north κ) (south κ) := crossed_pair m.ratio (.inl false : Pair n)
  refine Reading.average_joint hn (fun i hi => ?_)
  let k : Position n := (⟨i,hi⟩,.inl false)
  have ht := hs.joint hw m.tested.unit m.tested.base.vacuum.unit (angle n i)
  have hg : ∀ z ∈ start k κ, ∀ w ∈ finish k κ, 16*a < dist z w :=
    hc.separate m.ratio (angle n i)
  have hp : Disjoint (start k κ) (finish k κ) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have hb := hg z hz z hz'
    rw [dist_self] at hb
    exact hb.not_ge (mul_nonneg (by norm_num) m.step.le)
  obtain ⟨U,hx,hΩ,hu⟩ := hs (angle n i)
  have hq : FiniteInfo x (M (start k κ)) (M (finish k κ)) := by
    have hh := m.ordinary.quarter
    rw [hu _ hw.first hw.first_bounded,hu _ hw.last hw.last_bounded] at hh
    exact preserve U m.tested.unit hx hh
  have hv : FiniteInfo Ω (M (start k κ)) (M (finish k κ)) := by
    have hh := m.ordinary.quarter_vacuum
    rw [hu _ hw.first hw.first_bounded,hu _ hw.last hw.last_bounded] at hh
    exact preserve U m.tested.base.vacuum.unit hΩ hh
  exact ht.trans (m.joint (hd.start k) (hd.finish k) hp
    (union_subset ((arc_start k).family.inside κ m.ratio)
      ((arc_finish k).family.inside κ m.ratio)) (he.pair k).left (he.pair k).right
        (he.pair k).whole hq hv hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
