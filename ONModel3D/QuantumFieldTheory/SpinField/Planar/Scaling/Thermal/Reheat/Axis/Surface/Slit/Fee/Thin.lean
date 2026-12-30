module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Thin.Decouple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A curved column shrinks to a compact transverse set. The
corresponding local algebra is scalar, so the limiting information
between its narrow neighborhoods and a separated window vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Filter Set Real MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open Equator.Loop.Time
open Light (Index)
open Equator.Arm.Opening.Guard (spot Flat Weak)
open Lower.Slit (Curve Column column_norm column_mono column_compact column_near
  radius_top steep exists_small_window mesh_cover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {b : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  [TopologicalSpace.SeparableSpace H] {T : Translation H} {d δ : ℝ}

theorem compact_price (hV : (V : Filter Index) ≤ Light.mesh U) (hfee : Price b t U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (K : Kinematics G) (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs b G.vacuum (planeNet G.net) t V)
    (f : Curve) (hd : 0 < d) {D Y : Set ℂ} (hD : IsCompact D) (hy : IsOpen Y)
    (hY : Sweep.Window Y) (hsep : Disjoint D (closure Y)) (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∃ A X : Set ℂ,
      Sweep.Window A ∧ IsOpen X ∧ Sweep.Window X ∧ closure A ⊆ X ∧
      D ∩ Column f w d ⊆ A ∧ Disjoint (closure X) (closure Y) ∧
      mutualInfo G.vacuum (planeNet G.net X) (planeNet G.net Y) < δ := by
  have hC := column_compact hD f hd
  obtain ⟨X,hx,hX,hCX,hXY,hprice⟩ := exists_small_window hΩ hm hC hy hY
    (hsep.mono_left inter_subset_left)
    (fun h₁ h₂ h₃ h₄ h₅ => hp.finite hV hfee hΩ h₁ h₂ h₃ h₄ h₅)
    (Lower.Transverse.scalar K hT R hc hi hC (steep f hd D)) hδ
  obtain ⟨w,hw,hw',A,hA,hAX,hDA⟩ := column_near hD f hd hx hCX
  exact ⟨w,hw,hw',A,X,hA,hx,hX,hAX,hDA,hXY,hprice⟩

open scoped Topology

theorem compact_weak (hV : (V : Filter Index) ≤ Light.mesh U) (hfee : Price b t U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (K : Kinematics G) (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs b G.vacuum (planeNet G.net) t V)
    (he : Enlargement b G.vacuum (planeNet G.net) t V)
    (f : Curve) (hd : 0 < d) {D Y Z : Set ℂ} (hD : IsCompact D)
    (hy : IsOpen Y) (hY : Sweep.Window Y) (hZ : Sweep.Window Z)
    (hsep : Disjoint D (closure Y)) (hZY : closure Z ⊆ Y) (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ᶠ i in U, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ P Q : Finset Site, Flat P → Flat Q →
      (∀ x ∈ P, exp (-t i) • spot ω x ∈ D ∩ Column f w d) →
      (∀ y ∈ Q, exp (-t i) • spot ω y ∈ Z) → Weak (XY.freeState (b i)) P Q δ := by
  obtain ⟨a,ha,_,A,X,hA,hx,hX,hAX,hDA,hXY,hprice⟩ :=
    compact_price hV hfee hΩ hm K hT R hc hi hp f hd hD hy hY hsep
      (show 0 < (δ/4)^2/54 by positivity)
  filter_upwards [Ioo_mem_nhdsGT ha] with w hw
  filter_upwards [weak_uniform hV hfee hΩ hp he hA hZ hx hX hy hY hAX hZY hXY hδ hprice]
    with i hii
  intro ω hω P Q hP hQ hcol hfar
  exact hii ω hω P Q hP hQ (fun x hx => hDA
    ⟨(hcol x hx).1,column_mono f hd.le hw.2.le (hcol x hx).2⟩) hfar

theorem thin (ht : Tendsto t U atTop)
    (hV : (V : Filter Index) ≤ Light.mesh U) (hfee : Price b t U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (K : Kinematics G) (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs b G.vacuum (planeNet G.net) t V)
    (he : Enlargement b G.vacuum (planeNet G.net) t V)
    (f : Curve) (hd : 0 < d) : Thin b f U (fun i => exp (t i)*d) := by
  intro s ε hs hε
  obtain ⟨δ,hδ,hδ'⟩ := Guard.decouples 5 s ε hs hε
  obtain ⟨I,hI,D,Y,Z,hmesh,hcover⟩ := mesh_cover hs hd
  have hw : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ᶠ i in U, ∀ j : I, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ P Q : Finset Site, Flat P → Flat Q →
      (∀ x ∈ P, exp (-t i) • spot ω x ∈ D j ∩ Column f w d) →
      (∀ y ∈ Q, exp (-t i) • spot ω y ∈ Z j) → Weak (XY.freeState (b i)) P Q δ := by
    simp only [Filter.eventually_all]
    intro j
    obtain ⟨hD,hy,hY,hz,hZ,hd',hz'⟩ := hmesh j
    exact compact_weak hV hfee hΩ hm K hT R hc hi hp he f hd hD hy
      ⟨hy.measurableSet,hY⟩ ⟨hz.measurableSet,hZ⟩ hd' hz' hδ
  have hw' : ∀ᶠ w in 𝓝[>] (0:ℝ), w ∈ Ioo 0 (1/2 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨w,hw₀,hw₁⟩ := (hw'.and hw).exists
  refine ⟨w,hw₀.1,?_⟩
  have hR := radius_top ht hd
  filter_upwards [hw₁,hR.eventually hδ',hR.eventually_ge_atTop 1] with i hwk hdec h1
  intro ω hω P Q hP hQ hcol hfar hgap
  obtain ⟨j,hj,hj'⟩ := hcover f (t i) ω hω h1 w hw₀.1
    (hw₀.2.trans (by norm_num)) P Q hP hQ hcol hfar hgap
  refine hdec (b i) P Q ?_ hgap (hwk j ω hω P Q hP hQ hj hj')
  intro x hx
  have hn := column_norm f (zero_le_one.trans h1) hw₀.2.le (hcol x hx)
  exact (Equator.Arm.Opening.Guard.bounded hω (hP x hx) hn).trans (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
