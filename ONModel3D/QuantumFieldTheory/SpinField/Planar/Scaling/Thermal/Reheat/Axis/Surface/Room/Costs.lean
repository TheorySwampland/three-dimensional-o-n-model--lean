module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Source
import Mathlib.Tactic.Linarith

/-! The fixed-geometry rectangle estimate passes to all bounded
external factor tests. Only the physical sizes are fixed here.
The same temperature sequence supplies all four physical costs,
in every fixed system of length units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room

open Filter MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox lineBox_disjoint)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Pulse.Short (ExteriorBound mutual_le_of_bounded)
open UniqueCFT.Geometry.Wedge (Net)
open Equator.Loop.Time
open Lower.Contact (test)
open Lower.Rectangle (exterior_closure)
open Equator.Window.Pulse

def Panels (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ)
    (ω : Circle × ℂ) (C : ℝ) : Prop :=
  ∀ x y W D d : ℝ, 0 < W → 0 < D → 0 < d → ∀ᶠ i in U,
    let N := exp (t i)
    ∀ᶠ n in atTop, ∀ {Z P Q : Finset Sweep.Site}, Z ⊆ Equator.Plane.layer n →
      P ⊆ Equator.Plane.layer n \ Z → Q ⊆ Equator.Plane.layer n \ Z →
      Disjoint P Q → (∀ j ∈ P, InRectangle (N*x) (N*y) (N*W) (N*D) (position ω j)) →
      (∀ j ∈ Q, Outside (N*x) (N*y) (N*W) (N*D) (N*d) (position ω j)) →
      info (record (b i) n) Z P Q ≤ C * (1 + max (N*W) (N*D) / (N*d))

def Rectangles (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ ω : Circle × ℂ, ω.2 ∈ cell ∧ Panels b t U ω C

variable {b : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ}

theorem Rectangles.shift (h : Rectangles b t U) (s : ℝ) : Rectangles b (fun i => t i+s) U := by
  obtain ⟨C,hC,ω,hω,h⟩ := h
  refine ⟨C,hC,ω,hω,fun x y W D d hW hD hd => ?_⟩
  have hs := exp_pos s
  simpa only [exp_add,mul_assoc] using h (exp s*x) (exp s*y) _ _ _
    (mul_pos hs hW) (mul_pos hs hD) (mul_pos hs hd)

private theorem exterior_cost {ω : Circle × ℂ} {C x y W D d ε : ℝ} (h : Panels b t U ω C)
    (hW : 0 < W) (hD : 0 < D) (hd : 0 < d) (hε : 0 < ε) {B : Set ℂ} (hw : Sweep.Window B)
    (hB : B ⊆ (closure (lineBox (x-d) (y-d) (W+2*d) (D+2*d)))ᶜ) :
    ∀ᶠ j in Light.mesh U,
      Patch.cost b (test t (fun _ => ω) (lineBox x y W D)) (test t (fun _ => ω) B) j <
        C*(1+max W D/d)+ε := by
  let A := lineBox x y W D
  let P := test t (fun _ => ω) A
  let Q := test t (fun _ => ω) B
  have hA : Sweep.Window A := ⟨(isOpen_lineBox x y W D).measurableSet,isBounded_lineBox x y W D⟩
  apply Light.eventually_mesh.mpr
  filter_upwards [h x y W D d hW hD hd] with i hi
  let N := exp (t i)
  have hN' : 0 < N := exp_pos _
  have hind : ∀ j ∈ P i 0, InRectangle (N*x) (N*y) (N*W) (N*D) (position ω j) := by
    intro j hj
    obtain ⟨z,hz,hz'⟩ := (mem_sites (hA.magnify hN').bounded).mp hj
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
    rw [← hz']
    unfold InRectangle
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,← mul_add,mul_le_mul_iff_right₀ hN']
    exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩
  have hout : ∀ j ∈ Q i 0, Outside (N*x) (N*y) (N*W) (N*D) (N*d) (position ω j) := by
    intro j hj
    obtain ⟨z,hz,hz'⟩ := (mem_sites (hw.magnify hN').bounded).mp hj
    rw [← hz']
    unfold Outside
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,← mul_add,← mul_sub,
      mul_le_mul_iff_right₀ hN']
    by_contra! hs
    exact hB hz (subset_closure (show z ∈ lineBox (x-d) (y-d) (W+2*d) (D+2*d) from
      ⟨hs.1,by linarith only [hs.2.1],hs.2.2.1,by linarith only [hs.2.2.2]⟩))
  have hdis : Disjoint (P i 0) (Q i 0) := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨a,ha,ha'⟩ := (mem_sites (hA.magnify hN').bounded).mp hj
    obtain ⟨b,hb,hb'⟩ := (mem_sites (hw.magnify hN').bounded).mp hj'
    have he : a=b := by
      simpa only [inv_smul_smul₀ hN'.ne'] using congrArg (fun z : ℂ => N⁻¹ • z) (ha'.trans hb'.symm)
    exact (Set.disjoint_left.mp (lineBox_disjoint x y W D hd)) (he ▸ ha) (hB hb)
  filter_upwards [hi, Equator.Plane.Limit.eventually_layer (P i 0), Equator.Plane.Limit.eventually_layer (Q i 0)]
    with n hn hpn hqn
  have hl := hn (Z := ∅) (P := P i 0) (Q := Q i 0) (Finset.empty_subset _)
    (by simpa using hpn) (by simpa using hqn) hdis hind hout
  rw [← mul_max_of_nonneg _ _ hN'.le, mul_div_mul_left _ _ hN'.ne'] at hl
  exact (Patch.limit (A := P) (C := Q) b i n hdis hpn hqn).eventually_lt_const
    (hl.trans_lt (lt_add_of_pos_right _ hε))

theorem physical_exterior {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H}
    {l : Filter Light.Index} [l.NeBot]
    (hrect : Rectangles b t U) (hl : l ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hPairs : Pairs b Ω (planeNet N) t l) :
    ∃ C : ℝ, 0 ≤ C ∧ ExteriorBound Ω (planeNet N) C := by
  obtain ⟨C,hC,ω,hω,hbound⟩ := hrect
  refine ⟨C,hC,?_⟩
  intro x y W D d hW hD hd F hf hF
  apply mutual_le_of_bounded hΩ hm isClosed_closure.isOpen_compl (lineBox_disjoint x y W D hd) hf hF
  intro B ho hb hB
  let A := lineBox x y W D
  have ha : Sweep.Window A := ⟨(isOpen_lineBox x y W D).measurableSet,isBounded_lineBox x y W D⟩
  have hw : Sweep.Window B := ⟨ho.measurableSet,hb⟩
  have hs := hPairs (fun _ => ω) (fun _ => hω) (isOpen_lineBox x y W D) ha ho hw
    (exterior_closure hd hB)
  by_contra! ht'
  let ε := (mutualInfo Ω F (planeNet N B) - C*(1+max W D/d))/2
  have hε : 0 < ε := half_pos (sub_pos.mpr ht')
  have he : C*(1+max W D/d)+ε < mutualInfo Ω F (planeNet N B) := by
    unfold ε
    linarith only [ht']
  have hhigh := hs.factor (Patch.positive b _ _) (Patch.normalized b _ _) hΩ
    (hm.locality ((lineBox_disjoint x y W D hd).mono_right hB)) hf hF he
  have hlow := (exterior_cost hbound hW hD hd hε hw hB).filter_mono hl
  obtain ⟨i,hh,hh'⟩ := (hhigh.and hlow).exists
  exact hh.not_gt hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Costs

open Filter Real
open Equator.Loop.Time
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {b : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]

theorem of_bounds (hprice : Price b t U) (hroom : Room.Bounds b t U)
    (hrect : Room.Rectangles b t U)
    (hΩ : ‖G.vacuum‖ = 1) (K : Kinematics G)
    (hm : PlanarLocal (planeNet G.net)) (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : CircleCover (planeNet G.net) 1) (ho : Notch.Outer (planeNet G.net))
    (hv : V ≤ Light.mesh U) (hp : Pairs b G.vacuum (planeNet G.net) t V)
    (he : Enlargement b G.vacuum (planeNet G.net) t V) : Costs G :=
  ⟨Room.isolated (S := K.system) hprice hroom rfl hv hΩ hm hr hc ho hp he,
    Room.range (S := K.system) hprice hroom rfl hv hΩ hm hr hc ho hp he,
    Room.physical_exterior hrect hv hΩ hm hp,
    Room.probe hprice hroom hv hΩ hm hr hc ho hp he⟩

theorem scales (hprice : Price b t U) (hroom : Room.Bounds b t U)
    (hrect : Room.Rectangles b t U)
    (hΩ : ‖G.vacuum‖ = 1) (K : Kinematics G)
    (hm : PlanarLocal (planeNet G.net)) (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : ∀ R : ℝ, 0 < R → CircleCover (planeNet G.net) R) (ho : Notch.Outer (planeNet G.net))
    (hv : V ≤ Light.mesh U) (hp : Pairs b G.vacuum (planeNet G.net) t V)
    (he : Enlargement b G.vacuum (planeNet G.net) t V) (s : ℝ) : Costs (Lower.Scale.ground G s) :=
  of_bounds (hprice.shift s) (hroom.shift s) (hrect.shift s)
    hΩ (Lower.Scale.kinematics K s) (Lower.Scale.planar hm s) (Lower.Scale.rigid hr s)
    (Lower.Scale.circle (hc _ (exp_pos s))) (Lower.Scale.outer ho s) hv (hp.shift s) (he.shift s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Costs
end
