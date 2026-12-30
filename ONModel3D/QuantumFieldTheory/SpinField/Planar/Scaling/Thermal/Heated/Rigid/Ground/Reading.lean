module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Band

/-! A polynomially bounded reading is represented in the band
at its own growth exponent. The spectral gap is taken on the
single limiting magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage prediction)
open Horizon (Scale reflect mirror_decay)
open Truncate (Strong high high_nonneg high_pow)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {m : Scale ν S hS p Q} {γ : ℝ} {l : ℕ → Observable → ℝ}


theorem level (m : Scale ν S hS p Q) : Level m.u m.β m.law := ⟨m.late,m.pos,m.rows⟩

theorem initial {X : ℕ → Observable} (hX : m.Localized X) : Initial m.u m.β X := by
  obtain ⟨A,hA,ha⟩ := hX.controls
  refine ⟨hX.cont,A,hA,?_⟩
  filter_upwards [ha] with i hi
  refine ⟨hi.1,?_⟩
  have hq : 0 < 128 := by decide
  apply le_of_pow_le_pow_left₀ hq.ne' hA.le
  refine (Horizon.high_bound hq (hX.cont i) (hi.2 _ le_rfl)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Horizon.first_bound (hi.2 _ le_rfl))
    (by positivity : 0 ≤ A^(128-1:ℕ))).trans_eq ?_
  rw [← pow_succ,Nat.sub_add_cancel hq]

variable (r : Bond.Radial Q Δ μ)
    {ι : Type} [Fintype ι] {w : ι → Word} {c : ι → ℝ}
    {x : ∀ j, ℕ → Fin (w j).length → Site} {W : Ultrafilter ℕ}

theorem Power.packet (hl : Power m.u m.β l γ)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hγ : γ ≤ 95/32) (hd : 0 ≤ d) (hγd : γ < d)
    (hx : ∀ i, m.Tracks (w i) (x i))
    (hp : combine w c (vector (magneticExtension r.K) Δ) ∈
      (Band (magneticExtension r.K) Δ d)ᗮ) :
    Tendsto (fun i => ∑ j, c j * l i (m.sample r (w j) (x j) i)) atTop (𝓝 0) := by
  have hm : Decay m.u m.law (m.packet r w c x) d := by
    refine (level m).decay (4^d * ‖combine w c (vector (magneticExtension r.K) Δ)‖) ?_
    intro v H hv t ht ht'
    exact ⟨_,mirror_decay (m.geometry r) hd ht hp,
      m.mirror_limit r hv (by linarith only [ht]) ht' hx⟩
  have ht := hl.vanish (level m) (initial (m.localized r (c := c) hx)) hγ hd hγd hm
  refine ht.congr' ?_
  filter_upwards [hr] with i hi
  exact hi.sum Finset.univ c (fun j => m.continuous_sample r _ (x j) i)

theorem Power.reading (hl : Power m.u m.β l γ)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hg : 0 ≤ γ) (hγ : γ ≤ 95/32) (hW : (W : Filter ℕ) ≤ atTop) :
    ∃ y ∈ Band (magneticExtension r.K) Δ γ, m.Represents r l W y := by
  obtain ⟨_,_,hf⟩ := Dose.Sphere.count m.base.free m.base.nonzero m.base.recovers Current.bounded_twist
  have h := m.geometry r
  obtain ⟨d,hd,_,he⟩ := band_gap h.conformal h.bounded
    (show γ < 3 by linarith only [hγ]) (hf m.realized r _).1
  have ht := hl.growth hγ m rfl rfl hr
  choose L hL using ht.values r hW
  have htest {J : Type} [Fintype J] (a : J → Word) (c : J → ℝ)
      (hp : combine a c (vector (magneticExtension r.K) Δ) ∈
        (Band (magneticExtension r.K) Δ d)ᗮ) : ∑ i, c i * L (a i) = 0 := by
    have hv := tendsto_finsetSum Finset.univ fun j _ => (hL (a j)).const_mul (c j)
    exact tendsto_nhds_unique hv
      ((hl.packet r (w := a) (x := fun j => m.round (a j)) hr hγ (hg.trans hd.le) hd
        (fun j => m.tracks_round _) hp).mono_left hW)
  have : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ d) := (hf m.realized r d).1
  rw [← he]
  have ha : ∀ X : Raw, lin (vector (magneticExtension r.K) Δ) X ∈
      (Band (magneticExtension r.K) Δ d)ᗮ → lin L X = 0 := by
    intro X hx
    rw [lin_combine] at hx ⊢
    exact htest _ _ hx
  obtain ⟨y,hy,hy'⟩ := Horizon.represent _ _ _ ha
  refine ⟨y,hy,fun a z hz => ?_⟩
  have hv := ((ht.stable r a hz).mono_left hW).add (hL a)
  rw [zero_add,hy'] at hv
  exact hv.congr fun i => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground
end
