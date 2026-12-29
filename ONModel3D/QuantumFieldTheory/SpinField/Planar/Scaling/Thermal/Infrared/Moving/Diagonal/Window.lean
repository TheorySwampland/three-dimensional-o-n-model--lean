module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Window.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Diagonal.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Neutral.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Finite

/-! The actual diagonal supplies the chart, both exterior observations
and one neutral inverse orbit. The magnetic menu and the test on its
highest nonzero limit are the remaining inputs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Reheat (AxisLimit Growth componentKernel)
open Magnify (Ready)
open Expansion (Trial)
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (vacuum)
open Correlation (tick)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Eigen flow_one)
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
    (hH : H.Inside) (hD : 0 < D) (hM : 0 < M) (hK : 1 ≤ K)
    (ha : ∀ᶠ i in atTop, Ready (h.lattice hS i) D M)
    (hmenu : ∀ {b : ℕ → Length.Band} {a z : ℕ → Spacing},
      Reheat.Realization S b a z Y → Menu S b a z Δ)
    (htest :
      let A := componentKernel Y
      let e := Channel.bottom A Δ
      ∀ {b : ℕ → Length.Band} {a z : ℕ → Spacing} {L : ℕ → Row} {r s w : ℕ → ℝ},
        Reheat.Realization S b a z Y → Aligned L b a s → (∀ i, (L i).β = (b i).val) →
        Trial L G H r s w Δ (e+1/1000) D M K n →
        ∀ (g : Chart (unitLaw Y) A Δ) (hA : Geometry A Δ)
          {φ : ℕ → ℕ} {v : ℕ → Magnetic A Δ} {J : ℝ},
          StrictMono φ → Expansion.Represents g.image (form hS Δ a z L G H r w) φ v →
          Wedge.Inverse (magneticExtension A) Δ J (e+1/1000) (v 0) tick v →
          (∀ j, v j ∈ Dose.Leg.Insert.neutral A Δ) →
          (∀ j, ⟪v j,vacuum A Δ⟫_ℝ = 0) →
          ∀ d y, Tendsto (fun j => (tick j)^d • v j) atTop (𝓝 y) →
            Eigen (magneticExtension A) Δ d y → y ≠ 0 →
              Wedge.Positive y ∧ Wedge.Inserts d e y (Channel.ground hA e)) :
    Wedge.Recovers (h.lattice hS) P G H Y Δ (Channel.bottom (componentKernel Y) Δ + 1/1000) K n := by
  have hgeom := Sphere.geometry hS hY hs (by linarith only [hl]) hconf
  have hbounds := Channel.bounds hS hY hs hl hu hconf
  have hpos : 0 < Channel.bottom (componentKernel Y) Δ + 1/1000 := by
    linarith only [hbounds.1, hl]
  have hgap := hbounds.2.trans_le (min_le_left _ _)
  refine select hS h hT hq hz haxis hg ho hc hH hM hK ha ?_
  intro k r s w hs' hy hd ht
  have hrow := hd.realization ho.strict.positive
  have halign := alignment hd
  have hβ (i : ℕ) : (h.lattice hS (k i)).β =
      (⟨_, hd.band i⟩ : Length.Band).val := rfl
  have hActive (i : ℕ) : Length.Return.Active ((h.lattice hS ∘ k) i).state := by
    rw [halign.state]
    exact Length.Return.Active.band _
  have g := chart hrow hS hs hconf hg ho.strict.gap hc hC hgeom.bounded
  obtain ⟨φ,v,J,hφ,hr,hi,hcenter,hrecord⟩ :=
    orbit hS hrow hs g halign (hmenu hrow) ht hpos hgap (Wall.finite hS hY hs hl.le hconf)
  have hneutral := Symmetry.neutral hS hY hs hl hu hconf hgeom hrow halign hβ
    ht hD hActive hφ hr hi
  have hf := Detector.matched hS h k Δ hs' ho.strict.positive
  have hread₁ := hf.converges (t := ⟨1,zero_lt_one⟩) hrow hs g halign hβ ht hD
    hφ hr hgeom (hcenter 0) ho hy le_rfl
  have hread₂ := hf.converges (t := ⟨2,zero_lt_two⟩) hrow hs g halign hβ ht hD
    hφ hr hgeom (hcenter 0) ho hy one_le_two
  have hre (t : ℝ) :
      measured (h.lattice hS ∘ k) G H Correlation.outer r s w t ∘ φ =
        measured (h.lattice hS ∘ k ∘ φ) G H Correlation.outer (r ∘ φ) (s ∘ φ) (w ∘ φ) t := by
    funext i
    simp only [Function.comp_apply, measured]
  refine ⟨φ,hφ,hgeom,v 0,J,tick,v,
    ⟨hi,hneutral,hcenter,htest hrow halign hβ ht g hgeom hφ hr hi hneutral hcenter⟩,
    ?_,?_,hrecord⟩
  · simpa only [hre, inv_one, flow_one hgeom.conformal hgeom.bounded] using hread₁
  · simpa only [hre, one_div] using hread₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Window
