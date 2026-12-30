module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Fitted.Orientation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Pair

/-! Recover both sides of a separated pair in the joint matrix
of the moving Gibbs state, with a single choice of realisation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter Set Real Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Equator.Loop.Time
open Light (Index)
open Light.Ultra Light.Recover
open Lower.Contact (test pair_fit strong_interior fixed_margin patch_fit remove_fit)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {b : ℕ → Length.Band}

theorem strong_mesh {P Q : Light.Patch} {W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer}
    {A B : VonNeumannAlgebra H}
    (h : ∀ᶠ p : Index in V, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1)
    {l : Filter ℕ} (hu : (V : Filter Index) ≤ Light.mesh l) (hv : W Ω = vector V (state b))
    (ha : Localized V W P A) (hb : Localized V W (P.remove Q) B) :
    Light.Strong V (Patch.joint b P Q) Ω A B := by
  refine joint V (view (Light.Wave.coords P Q h) W) (digits_atTop hu)
    (Patch.joint_eq_array b P Q) ?_ (ha.west h) (hb.east h)
  have he : view (Light.Wave.coords P Q h) W Ω =
      vector V (Light.Wave.vacuum (Patch.array b P Q) (Patch.array_trace b P Q)) := by
    apply (Light.Wave.coords P Q h).unitary.injective
    rw [unitary_view,hv,Patch.coords_vacuum]
  rw [he]
  exact Light.Wave.rep_vacuum _ _ _

theorem pairs_of_fitted (hV : (V : Filter Index) ≤ Light.mesh U)
    (hm : PlanarLocal (planeNet N))
    (hLoc : FittedLocalization b Ω (planeNet N) t V) : Pairs b Ω (planeNet N) t V := by
  intro ω hω A B hA hwA hB hwB hd
  obtain ⟨W,hΩ,hLoc⟩ := hLoc ω hω
  let P := test t ω A
  let Q := test t ω B
  have hGap : Disjoint A B := hd.mono subset_closure subset_closure
  have hFit := pair_fit (t := t) (ω := ω) hV hwA hwB hGap
  have hLayer := hFit.mono fun _ h => h.2
  have hstrong : Light.Strong V (Patch.joint b P Q) Ω (planeNet N A) (join (planeNet N ∅) (planeNet N B)) := by
    apply strong_interior hm isOpen_empty hB hA (by simpa only [empty_union] using hGap)
    intro D C E _ hC hE hD hCB hEA
    have hwC : Window C := ⟨hC.measurableSet,hwB.bounded.subset (subset_closure.trans hCB)⟩
    have hwE : Window E := ⟨hE.measurableSet,hwA.bounded.subset (subset_closure.trans hEA)⟩
    obtain ⟨δ,hδ,hP⟩ := fixed_margin (t := t) (ω := ω) (U := U) hA hwA hEA
    obtain ⟨ε,hε,hQ⟩ := fixed_margin (t := t) (ω := ω) (U := U) hB hwB hCB
    have hwest := hLoc hE hwE P (patch_fit (Q := Q) hLayer) ⟨δ,hδ,
      (Light.eventually_mesh.mpr (hP.mono fun _ hi => .of_forall fun n => .of_forall fun _ => hi n)).filter_mono hV⟩
    have heast : Localized V W (P.remove Q) (planeNet N C) := by
      refine hLoc hC hwC (P.remove Q) (remove_fit hLayer) ⟨ε,hε,?_⟩
      have hQ' : ∀ᶠ p : Index in V, ∀ a ∈ test t ω C p.1 p.2.1, ∀ b,
          ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*ε → b ∈ Q p.1 p.2.1 :=
        (Light.eventually_mesh.mpr (hQ.mono fun _ hi => .of_forall fun n => .of_forall fun _ => hi n)).filter_mono hV
      filter_upwards [hQ',hFit] with p hp hh a ha b hb
      have hq := hp a ha b hb
      exact Finset.mem_sdiff.mpr ⟨hq,fun hp => Finset.disjoint_left.mp hh.1 hp hq⟩
    exact (strong_mesh hLayer hV hΩ hwest heast).mono le_rfl
      (PulseWord.Algebra.join_le.mpr ⟨planeNet_monotone N
        (subset_closure.trans (hD.trans (empty_subset _))),le_rfl⟩)
  exact hstrong.mono le_rfl (le_join_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
