module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Costs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Seam.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Local

/-! Assemble the physical source from its finite matrix estimates.
The price, slit, far-disk and rectangle tests are all made on the same
sequence of temperature rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Filter Set Real MeasureTheory
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Light (Index)
open Light.Ultra Light.Recover
open Lower.Splitting (scalar_split empty_scalar windows split_of_finite)

structure Estimates (b : ℕ → Length.Band) (t : ℕ → ℝ) (U : Ultrafilter ℕ) : Prop where
  price : Price b t U
  distant : Decay.Distant b t U
  room : Room.Bounds b t U
  rectangles : Room.Rectangles b t U
  slit : Slit.Fees b t U

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : ℕ → Length.Band}

theorem local_split [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    (hV : V ≤ Light.mesh U) (hq : Price b t U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (ho : Notch.Outer (planeNet G.net))
    (hi : ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H))
    (hp : Pairs b G.vacuum (planeNet G.net) t V) : TypeI.LocalSplit (planeNet G.net) := by
  intro P Q hQ hPQ
  rcases Q.eq_empty_or_nonempty with rfl|hne
  · apply scalar_split
    exact fun _ ha => empty_scalar hm hi (hm.isotone hPQ.subset ha)
  have he := hp.exterior hV hq hΩ hm ho
  obtain ⟨A,B,hP,hQ',h,hi',ha,hb,hd,hA,hB⟩ :=
    windows (G := G) hm hr hh hi he hPQ hQ hne
  exact split_of_finite hΩ h hi' ha hb hd hA hB hP hQ'

variable {G : Ground H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}

def Source.of_estimates [TopologicalSpace.SeparableSpace H]
    (a : Estimates b t U) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (K : Kinematics G) (T : Translation H)
    (hT : T.Covariant G.net.alg) (hτ : ∀ d, T.op d G.vacuum = G.vacuum)
    (R : RailMotion G.net G.vacuum 0)
    (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net))
    (hc : Notch.Compatible (planeNet G.net) G.net)
    (ho : Notch.Outer (planeNet G.net))
    (W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer)
    (hw : W G.vacuum = vector V (state b))
    (hl : ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Light.Patch,
      (∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
        ∀ a ∈ Lower.Contact.test t (fun _ => (1,0)) A p.1 p.2.1, ∀ b,
          ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
      Localized V W P (planeNet G.net A))
    (he : Enlargement b G.vacuum (planeNet G.net) t V) : Source G := by
  have h := fitted_localization (t := t) ht hV hr ⟨W,hw,hl⟩
  have hp := pairs_of_fitted hV hm h
  have hi := h.irreducible (G := G) hV a.distant ho
  have hh := Lower.Seam.horizontal hc hr (Slit.diameter a.price a.slit hV h.unit hm hp he)
  have hs := Slit.circles a.price hV h.unit hm hr hc hp he a.slit
  exact ⟨h.unit,K,T,hT,hτ,R,hh,hm,hs,ho,
    local_split (G := G) hV a.price h.unit hm hr hh ho hi hp,
    Costs.scales a.price a.room a.rectangles h.unit K hm hr hs ho hV hp he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
