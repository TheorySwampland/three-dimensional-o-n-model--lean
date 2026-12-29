module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Vanishing

/-! A single orientation pair suffices. The same calculation covers
different energies and a supporting pair inside one eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg (half pair pair_lt half_twice flip normalized)
open Thermal.Dose.Leg.Insert (site site_radius action action_basis buffer neutral)
open Thermal.Infrared.Replica.Endpoint (field middle column)
open Thermal.Crossing (Spectrum)
open NonGaussian.Pairing (WordBound)

namespace Column

variable {Q : FieldLaw 2} {μ : Spectrum} {i : Fin 3} {k : ℕ} {b : Bool}

open Thermal.Dose.Neutral.Dipole (vacuum)
open Thermal.Infrared.Wedge.Ground (vacuum_mem)
open NonGaussian (betaChi)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) (r : Thermal.Bond.Radial Q Δ μ)
    (p : Profile r.K Δ) (hw : WordBound Q) {x y : Magnetic r.K Δ}

open Thermal.Infrared
open Thermal.Infrared.Wedge (matrix legs)
open Thermal.Infrared.Replica
open Thermal.Dose.Leg.Insert (buffer_small)
open Double (determinant)

variable {d e : ℝ} (hu : Δ ≤ 3/4)

open Thermal.Dose.Leg
open Thermal.Dose.Leg.Insert (site_ne site_inside)
open Thermal.Dose.Neutral.Dipole (base)
open Stress.Fusion.Odd

include hν hS hf hQ hw

theorem inserts (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (hc : ⟪x,vacuum r.K Δ⟫_ℝ = 0) (he : Eigen (magneticExtension r.K) Δ e y)
    (ho : ⟪x,y⟫_ℝ = 0) (ht : Thermal.Dose.Leg.flip r.K Δ i y = y)
    (hp : ∀ s, 0 < s → s < 1/4 → p.Positive hu s x y) (d : ℝ) :
    Wedge.Inserts d e x y := by
  refine ⟨i,?_⟩
  filter_upwards [vanish hν hS hf hQ r p hw hu hx hy hc he ho ht hp d] with k hk b
  rw [ho,hk b]
  intro ε hε
  exact ⟨0,0,by simpa using hε,by simp⟩

theorem amplitude (hs : realSpan r.K Δ ≤ sector Δ (Magnet.state r.K Δ 0))
    (hb : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ (Δ+1)))
    (hd : 0 < d) (he : 0 < e) (hx : x ∈ neutral r.K Δ) (hy : y ∈ neutral r.K Δ)
    (hc : ⟪x,vacuum r.K Δ⟫_ℝ = 0) (hey : Eigen (magneticExtension r.K) Δ e y)
    (hlx : Wedge.DipoleLaw r.K Δ d x) (hly : Wedge.DipoleLaw r.K Δ e y)
    (ho : ⟪x,y⟫_ℝ = 0) (ht : Thermal.Dose.Leg.flip r.K Δ i y = y)
    (hp : ∀ s, 0 < s → s < 1/4 → p.Positive hu s x y) :
    ⟪x,base r.K Δ⟫_ℝ * ⟪y,base r.K Δ⟫_ℝ = 0 := by
  let Y := legs i d e x y
  have hr : ∀ j, Y j ∈ realSpan r.K Δ := by
    rintro (_ | b)
    · exact pole_real (site_ne _) (site_inside _)
    cases b
    · exact Insert.real r p.geometry hw _ d hx
    exact Insert.real r p.geometry hw _ e hy
  have hz : ∀ j, Balanced (Thermal.Dose.Leg.pair i).2 (Y j) := by
    rintro (_ | b)
    · exact Insert.balanced_site p.geometry (pair_lt i).ne
    cases b
    · exact Wedge.transverse r p.geometry hw hlx (pair_lt i).ne
    exact Wedge.transverse r p.geometry hw hly (pair_lt i).ne
  exact Wedge.separate (Y := Y) (v := false) (w := true) p.geometry
    (by linarith only [p.lower]) (by linarith only [hu]) hs hb rfl hr hz
    (Wedge.responds r p.geometry hw hlx i) (Wedge.responds r p.geometry hw hly i) hd he
    (vanish hν hS hf hQ r p hw hu hx hy hc hey ho ht hp d)

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
