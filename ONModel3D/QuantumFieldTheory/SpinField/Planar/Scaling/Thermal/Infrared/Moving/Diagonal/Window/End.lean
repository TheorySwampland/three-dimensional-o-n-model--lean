module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Window.End.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Window.End.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Positive

/-! The actual fixed-layer readings give the tests on the highest
visible state of the heated inverse orbit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window.End

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Reheat (AxisLimit Growth componentKernel)
open Magnify (Ready)
open Dose.Neutral.Dipole (vacuum)
open Uniqueness.Rank.Radial Angular
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
    {η c C K M D Δ : ℝ} {G : ℝ → ℝ} {n : ℕ} {H : Dipole}

theorem recovers (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (haxis : AxisLimit ν S p T q u h.pos G)
    (ho : Reheat.Orbit P G η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hY : Y ∈ Reheat.family S) (hs : Scales Y Δ) (hl : 1/2 < Δ) (hu : Δ ≤ 3/4)
    (hconf : Conformal (componentKernel Y) Δ)
    (hH : H.Inside) (hH' : H.Admissible) (hD : 0 < D) (hM : 0 < M) (hK : 1 ≤ K)
    (ha : ∀ᶠ i in atTop, Ready (h.lattice hS i) D M)
    (hmenu : ∀ {b : ℕ → Length.Band} {a z : ℕ → Spacing},
      Reheat.Realization S b a z Y → Menu S b a z Δ)
    (hroot : ∀ (A : Response.Data ℕ) (x : Dose.Leg.Magnetic (componentKernel Y) Δ),
      Response.Source atTop A x → ∀ z, Initial.Root (componentKernel Y) Δ z →
        0 ≤ ⟪Double.wedge (vacuum (componentKernel Y) Δ) x,z⟫_ℝ) :
    Wedge.Recovers (h.lattice hS) P G H Y Δ (Channel.bottom (componentKernel Y) Δ + 1/1000) K n := by
  let e := Channel.bottom (componentKernel Y) Δ
  have he : 0 < e := (show 0 < 2*Δ by linarith only [hl]).trans_le
    (Channel.bounds hS hY hs hl hu hconf).1
  have hf : Channel.Floor (componentKernel Y) Δ e :=
    (Channel.automatic hS hY hs hl.le hconf).sup
  obtain ⟨μ,R,hR,hw,horth⟩ := Wedge.Kernel.realization hS hY hs hl hu hconf
  refine Window.recovers hS h hT hq hz haxis ho hg hc hC hY hs hl hu hconf hH hD hM hK ha hmenu ?_
  dsimp only
  intro b a z L r s w hrow halign hβ ht g hgeom φ v J hφ hr hi hneutral hcenter d y hy _ _
  have hresp j := Kelvin.measured hS hrow hs g halign hβ ht hD ho.strict.positive hH'
    hφ hr hi hgeom hg ho.strict.gap hc hC j
  have hc' := centered hy hcenter
  have hp := positive hgeom (Infrared.Pair.unitVacuum hgeom) hy hc'
    (fun j => hroot _ _ (hresp j))
  have hn : y ∈ Dose.Leg.Insert.neutral (componentKernel Y) Δ :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hy
      (Eventually.of_forall fun j => Submodule.smul_mem _ _ (hneutral j))
  let profile := Moving.Kernel.profile hrow hS hs hgeom hl
  have hcol (t : ℝ) (ht : 0 < t) (ht' : t < 1/4) :
      profile.Positive hu t y (Channel.ground profile.geometry e) :=
    angular_positive profile hu hy (fun j => profile.of_pair hu he hf
      (fun a => (hresp j).label_zero profile hu ht ht' a))
  exact ⟨hp,inserts R hR horth hw profile hu he hf hn hc' hp hcol⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window.End
