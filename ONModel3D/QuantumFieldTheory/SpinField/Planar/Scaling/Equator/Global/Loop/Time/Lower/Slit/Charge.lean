module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transverse.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.LimitWindow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.MeshThin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Separated

/-! A compact part of an arc admits a positive-width column with arbitrarily small information against a separated window. -/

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

theorem steep (f : Curve) (hd : 0 < d) (D : Set ℂ) :
    Transverse.Steep (UniqueCFT.Geometry.Pulse.plane '' (D ∩ Column f 0 d)) := by
  have h (z : ℂ) (hz : z ∈ Column f 0 d) : z.re = f.line d z.im := by
    have hh := hz.1
    rwa [zero_mul,abs_nonpos_iff,sub_eq_zero] at hh
  rintro _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩
  refine ⟨rfl,?_⟩
  simp only [UniqueCFT.Geometry.Pulse.plane,h z hz.2,h y hy.2]
  exact f.line_lip hd _ _

theorem compact_price (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (K : Kinematics G) (hT : T.Covariant G.net.alg) (R : RailMotion G.net G.vacuum 0)
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs G.vacuum (planeNet G.net) t V)
    (f : Curve) (hd : 0 < d) {D Y : Set ℂ} (hD : IsCompact D) (hy : IsOpen Y)
    (hY : Sweep.Window Y) (hsep : Disjoint D (closure Y)) (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∃ A X : Set ℂ,
      Sweep.Window A ∧ IsOpen X ∧ Sweep.Window X ∧ closure A ⊆ X ∧
      D ∩ Column f w d ⊆ A ∧ Disjoint (closure X) (closure Y) ∧
      mutualInfo G.vacuum (planeNet G.net X) (planeNet G.net Y) < δ := by
  have hC := column_compact hD f hd
  obtain ⟨X,hx,hX,hCX,hXY,hprice⟩ := exists_small_window hΩ hm hC hy hY
    (hsep.mono_left inter_subset_left)
    (fun h₁ h₂ h₃ h₄ h₅ => hp.finite hV ht hΩ h₁ h₂ h₃ h₄ h₅)
    (Transverse.scalar K hT R hc hi hC (steep f hd D)) hδ
  obtain ⟨w,hw,hw',A,hA,hAX,hDA⟩ := column_near hD f hd hx hCX
  exact ⟨w,hw,hw',A,X,hA,hx,hX,hAX,hDA,hXY,hprice⟩

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
