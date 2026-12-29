module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.MeshCover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Thin.Decouple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common width controls the information of all unmeasured planar pieces of a scaled curved slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Slit

open Filter Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Light (Index Patch)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Entropy.PulseWord.Algebra
open Arm.Opening.Guard (spot Flat)
open NonGaussian (betaChi)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}
  [TopologicalSpace.SeparableSpace H] {T : Translation H} {d s δ : ℝ}

open scoped Topology
open Arm.Opening.Guard (Weak)

theorem compact_weak (hν : IsFreeBoundaryState betaChi ν)
    (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (K : Kinematics G) (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs G.vacuum (planeNet G.net) t V)
    (he : Enlargement G.vacuum (planeNet G.net) t V)
    (f : Curve) (hd : 0 < d) {D Y Z : Set ℂ} (hD : IsCompact D)
    (hy : IsOpen Y) (hY : Sweep.Window Y) (hZ : Sweep.Window Z)
    (hsep : Disjoint D (closure Y)) (hZY : closure Z ⊆ Y) (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ᶠ i in U, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ P Q : Finset Site, Flat P → Flat Q →
      (∀ x ∈ P, exp (-t i) • spot ω x ∈ D ∩ Column f w d) →
      (∀ y ∈ Q, exp (-t i) • spot ω y ∈ Z) → Weak ν P Q δ := by
  obtain ⟨a,ha,_,A,X,hA,hx,hX,hAX,hDA,hXY,hprice⟩ :=
    compact_price hV ht hΩ hm K hT R hc hi hp f hd hD hy hY hsep
      (show 0 < (δ/4)^2/54 by positivity)
  filter_upwards [Ioo_mem_nhdsGT ha] with w hw
  filter_upwards [weak_uniform hν hV ht hΩ hp he hA hZ hx hX hy hY hAX hZY hXY hδ hprice]
    with i hii
  intro ω hω P Q hP hQ hcol hfar
  exact hii ω hω P Q hP hQ (fun x hx => hDA
    ⟨(hcol x hx).1,column_mono f hd.le hw.2.le (hcol x hx).2⟩) hfar

theorem radius_top (ht : Tendsto t U atTop) (hd : 0 < d) :
    Tendsto (fun i => exp (t i)*d) U atTop := by
  simpa only [Function.comp_apply,mul_comm d] using (tendsto_exp_atTop.comp ht).const_mul_atTop hd

theorem thin (hν : IsFreeBoundaryState betaChi ν)
    (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (K : Kinematics G) (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs G.vacuum (planeNet G.net) t V)
    (he : Enlargement G.vacuum (planeNet G.net) t V)
    (f : Curve) (hd : 0 < d) : Thin ν f U (fun i => exp (t i)*d) := by
  intro s ε hs hε
  obtain ⟨δ,hδ,hδ'⟩ := Arm.Opening.Guard.decouples hν 5 s ε hs hε
  obtain ⟨I,hI,D,Y,Z,hmesh,hcover⟩ := mesh_cover hs hd
  have hw : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ᶠ i in U, ∀ j : I, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ P Q : Finset Site, Flat P → Flat Q →
      (∀ x ∈ P, exp (-t i) • spot ω x ∈ D j ∩ Column f w d) →
      (∀ y ∈ Q, exp (-t i) • spot ω y ∈ Z j) → Weak ν P Q δ := by
    simp only [Filter.eventually_all]
    intro j
    obtain ⟨hD,hy,hY,hz,hZ,hd',hz'⟩ := hmesh j
    exact compact_weak hν hV ht hΩ hm K hT R hc hi hp he f hd hD hy
      ⟨hy.measurableSet,hY⟩ ⟨hz.measurableSet,hZ⟩ hd' hz' hδ
  have hw' : ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Ioo 0 (1/2 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨w,hw₀,hw₁⟩ := (hw'.and hw).exists
  refine ⟨w,hw₀.1,?_⟩
  have hR := radius_top ht hd
  filter_upwards [hw₁,hR.eventually hδ',hR.eventually_ge_atTop 1] with i hwk hdec h1
  intro ω hω P Q hP hQ hcol hfar hgap
  obtain ⟨j,hj,hj'⟩ := hcover f (t i) ω hω h1 w hw₀.1
    (hw₀.2.trans (by norm_num)) P Q hP hQ hcol hfar hgap
  refine hdec P Q ?_ hgap (hwk j ω hω P Q hP hQ hj hj')
  intro x hx
  have hn := column_norm f (zero_le_one.trans h1) hw₀.2.le (hcol x hx)
  exact (Arm.Opening.Guard.bounded hω (hP x hx) hn).trans (by linarith)

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
