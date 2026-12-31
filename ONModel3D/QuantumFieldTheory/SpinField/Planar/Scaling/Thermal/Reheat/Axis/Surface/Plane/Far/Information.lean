module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Fitted.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Collar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Information
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Scalar
import Mathlib.Tactic.Positivity

/-! A bounded information cost for nested windows and decay for
distant windows give finite information and a scalar commutant. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Set Metric Real
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic FiniteInfo)
open UniqueCFT.GNS.Spectrum.Completion (horizontal)
open Light.Plane (samplePoint)
open Light.Recover (remote_on Localized)
open Lower (lattice_gap)
open Lower.Surface (fixed_test sample_distance horizontal_plane)
open Surface.Plane.Duality (ExteriorTest)

theorem finite {χ : ℕ → Band} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)
    (hm : Tendsto (fun i => exp (t i) * Thermal.m (χ i)) U (𝓝 0))
    (hgen : Generation t (realize χ hV ht)) (hl : ExteriorTest χ hV ht)
    {A B : Set ℂ} (ha : IsOpen A) (hA : Sweep.Window A) (hb : IsOpen B) (hAB : closure A ⊆ B) :
    FiniteInfo (origin χ hV ht) (localNet χ hV ht A) (localNet χ hV ht B).commutant := by
  obtain ⟨r,hr,hsub⟩ := hA.bounded.isCompact_closure.exists_cthickening_subset_open hb hAB
  let D := thickening r (closure A)
  have hd : IsOpen D := isOpen_thickening
  have hD : Sweep.Window D := ⟨hd.measurableSet,hA.bounded.isCompact_closure.isBounded.thickening⟩
  have hAD : closure A ⊆ D := self_subset_thickening hr _
  have hDB : closure D ⊆ B := (closure_thickening_subset_cthickening r _).trans hsub
  let ω : ℕ → Circle × ℂ := fun _ => (1,0)
  let P := Lower.Contact.test t ω A
  let Q := Light.Recover.outside (Lower.Contact.test t ω D)
  have hPQ : ∀ᶠ p : Index in V, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1 := by
    refine (Light.eventually_mesh.mpr ?_).filter_mono hV
    apply Eventually.of_forall
    intro i
    filter_upwards [Equator.Plane.Limit.eventually_layer (P i 0)] with n hn
    exact .of_forall fun _ => Finset.union_subset hn Finset.sdiff_subset
  have hPfit : ∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p := hPQ.mono fun _ hp =>
    Equator.Plane.block_mono le_rfl (Finset.subset_union_left.trans hp)
  have hQfit : ∀ᶠ p in V, (P.remove Q).bits p ⊆ Light.Patch.total p :=
    hPQ.mono fun _ hp => Finset.subset_union_right.trans (P.fits Q hp)
  have hwest : Localized V (realize χ hV ht) P (localNet χ hV ht A) :=
    hl.localized ha hA hPfit (.of_forall fun _ => Finset.Subset.refl _)
  have heast : Localized V (realize χ hV ht) (P.remove Q) (localNet χ hV ht B).commutant := by
    intro Y hY
    rw [VonNeumannAlgebra.commutant_commutant,realize_observe]
    apply generated_observe χ hV ht hgen hb _ (remote_on hY hQfit)
    refine ⟨closure D,hD.bounded.isCompact_closure,hDB,.of_forall ?_⟩
    intro p x hx
    have hLayer := (Finset.mem_sdiff.mp hx).1
    have hVisible := (Finset.mem_sdiff.mp hx).2
    apply subset_closure
    by_contra h
    have hQ : x ∈ Q p.1 p.2.1 := Finset.mem_sdiff.mpr
      ⟨hLayer,fun hx' => h ((fixed_test hD _ _ _).mp hx')⟩
    have hxP : x ∉ P p.1 p.2.1 :=
      fun hx' => h (hAD (subset_closure ((fixed_test hA _ _ _).mp hx')))
    exact hVisible (Finset.mem_sdiff.mpr ⟨hQ,hxP⟩)
  have hstrong := Surface.strong_mesh hPQ hV (realize_origin χ hV ht) hwest heast
  obtain ⟨d,hd',hgap⟩ := lattice_gap hA hd.isClosed_compl
    (Set.disjoint_left.mpr fun _ hx hy => hy (hAD hx))
  obtain ⟨K,hK⟩ := Lower.Contact.size t ω hA
  have hremote : ∀ᶠ i in U, ∀ᶠ n in atTop, Q i n ⊆ Equator.Plane.layer n ∧
      ∀ x ∈ P i 0, ∀ y ∈ Q i n, exp (t i)*d ≤ ‖position (ω i) x - position (ω i) y‖ := by
    refine .of_forall fun i => .of_forall fun n => ⟨Finset.sdiff_subset,?_⟩
    intro x hx y hy
    change exp (t i)*d ≤ ‖position (1,0) x - position (1,0) y‖
    rw [← sample_distance t i]
    apply mul_le_mul_of_nonneg_left _ (exp_pos (t i)).le
    exact hgap _ ((fixed_test hA _ _ _).mp hx) _
      (fun hm => (Finset.mem_sdiff.mp hy).2 ((fixed_test hD _ _ _).mpr hm))
  obtain ⟨C,hC⟩ := Decay.cost_of_gap (Q := Q) hm (tendsto_exp_atTop.comp ht) hd' ω (.of_forall hK) hremote
  exact hstrong.finite (Surface.Patch.positive _ _ _) (Surface.Patch.normalized _ _ _)
    (origin_norm χ hV ht) (hC.filter_mono hV)

theorem irreducible {χ : ℕ → Band} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {hV : (V : Filter Index) ≤ Light.mesh U}
    {ht : Tendsto t U atTop}
    (hm : Tendsto (fun i => exp (t i) * Thermal.m (χ i)) U (𝓝 0))
    (hgen : Generation t (realize χ hV ht)) (hl : ExteriorTest χ hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet χ hV ht D) (origin χ hV ht)) :
    ∀ A ∈ (localNet χ hV ht univ).commutant,
      ∃ c : ℂ, A = c • (1 : Hilbert χ hV ht →L[ℂ] Hilbert χ hV ht) := by
  let M := localNet χ hV ht
  let N := horizontal hgen.generated
  have hplane (S : Set ℂ) (hs : IsOpen S) : planeNet N S = M S :=
    horizontal_plane hgen.generated S hs
  have hOuter : Notch.Outer (planeNet N) := by
    intro A B ha hb hn hAB
    rw [hplane _ isClosed_closure.isOpen_compl,hplane _ hb]
    exact outer hm hgen hl hcy ha hb hn hAB
  have hc : Cyclic (planeNet N univ) (origin χ hV ht) := by
    rw [hplane _ isOpen_univ]
    exact hcy univ isOpen_univ univ_nonempty
  change ∀ A ∈ (M univ).commutant, _
  rw [← hplane _ isOpen_univ]
  apply Surface.irreducible_of_localized (b := χ) (origin_norm χ hV ht) hc hOuter hV
  intro ε hε
  let ω : ℕ → Circle × ℂ := fun _ => (1,0)
  have htw := Current.bounded_twist
  have hIsland := Guard.island (Guard.slit_of_twist htw) (Sheet.moment htw) small_bound
  obtain ⟨L,hL,hi⟩ := Decay.distant hIsland (Guard.thin htw) hm ht ((ε/4)^2/54) (by positivity)
  obtain ⟨hFit,hRemove,hbound⟩ := Decay.window_of_record (ω := ω) hV hL hε hi
  let A := ball (0 : ℂ) 1
  let B := ball (L : ℂ) 1
  let P := Lower.Contact.test t ω A
  let Q := Lower.Contact.test t ω B
  have hBits : ∀ᶠ p : Index in V, P.bits p ∪ (P.remove Q).bits p ⊆ Light.Patch.total p :=
    hFit.mono fun _ hp => P.fits Q hp
  refine ⟨A,B,P,Q,realize χ hV ht,isOpen_ball,nonempty_ball.mpr one_pos,
    isOpen_ball,nonempty_ball.mpr one_pos,hFit,realize_origin χ hV ht,?_,?_,hbound⟩
  · rw [hplane _ isOpen_ball]
    exact hl.localized isOpen_ball (window_ball _ _)
      (hBits.mono fun _ hp => Finset.subset_union_left.trans hp) (.of_forall fun _ => Finset.Subset.refl _)
  · rw [hplane _ isOpen_ball]
    refine hl.localized isOpen_ball (window_ball _ _)
      (hBits.mono fun _ hp => Finset.subset_union_right.trans hp) ?_
    filter_upwards [hRemove] with p hp
    rw [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far
end
