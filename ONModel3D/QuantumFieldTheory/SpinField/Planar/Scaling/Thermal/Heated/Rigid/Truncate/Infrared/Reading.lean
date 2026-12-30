module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Gap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Band

/-! A high-moment reading of polynomial growth factors on the exact infrared radial band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Horizon (mirror_decay)
open Ground (Power Decay)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {ι : Type} [Fintype ι] {w : ι → Word} {c : ι → ℝ}
    {x : ∀ j, ℕ → Fin (w j).length → Site} {W : Ultrafilter ℕ}
    {l : ℕ → Observable → ℝ}

include hd

theorem packet_vanish (hl : Power m.u m.β l γ)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hγ : γ ≤ 95/32) (hd' : 0 ≤ d) (hγd : γ < d)
    (hx : ∀ i, m.Tracks (w i) (x i))
    (hp : combine w c (vector (magneticExtension r.K) Δ) ∈
      (Band (magneticExtension r.K) Δ d)ᗮ) :
    Tendsto (fun i => ∑ j, c j * l i (m.sample r (w j) (x j) i)) atTop (𝓝 0) := by
  have hm : Decay m.u m.law (m.packet r w c x) d := by
    refine m.level.decay (4^d * ‖combine w c (vector (magneticExtension r.K) Δ)‖) ?_
    intro v H hv t ht ht'
    exact ⟨_,mirror_decay hd.geometry hd' ht hp,
      m.mirror_limit r hd hv (by linarith only [ht]) ht' hx⟩
  have ht := hl.vanish m.level (m.localized r hd (c := c) hx) hγ hd' hγd hm
  refine ht.congr' ?_
  filter_upwards [hr] with i hi
  exact hi.sum Finset.univ c (fun j => m.continuous_sample r _ (x j) i)

theorem stable (hl : Power m.u m.β l γ)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hγ : γ ≤ 95/32) (a : Word) {y z : ℕ → Fin a.length → Site}
    (hy : m.Tracks a y) (hz : m.Tracks a z) :
    Tendsto (fun i => l i (m.sample r a y i) - l i (m.sample r a z i)) atTop (𝓝 0) := by
  let w : Fin 2 → Word := fun _ => a
  let x : ∀ j, ℕ → Fin (w j).length → Site := ![y,z]
  have hx : ∀ i, m.Tracks (w i) (x i) := by
    intro i
    fin_cases i
    · exact hy
    exact hz
  have hp : combine w ![1,-1] (vector (magneticExtension r.K) Δ) ∈
      (Band (magneticExtension r.K) Δ 3)ᗮ := by simp [combine,w,Fin.sum_univ_two]
  have h := m.packet_vanish r hd hl hr hγ (by norm_num : (0:ℝ) ≤ 3)
    (by linarith only [hγ]) hx hp
  simpa only [w,x,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    one_mul,neg_one_mul,← sub_eq_add_neg] using h

theorem values (hl : Power m.u m.β l γ) (hW : (W : Filter ℕ) ≤ atTop) (a : Word) :
    ∃ t, Tendsto (fun i => l i (m.sample r a (m.round a) i)) W (𝓝 t) := by
  obtain ⟨A,hA,ha⟩ := m.sample_bounded r hd (m.tracks_round a)
  obtain ⟨C,hC,hc⟩ := hl
  let D := C * ((2:ℕ):ℝ)^γ * A
  let f i := l i (m.sample r a (m.round a) i)
  have hh : ∀ᶠ i in (W : Filter ℕ), f i ∈ Set.Icc (-D) D := by
    apply Eventually.filter_mono hW
    filter_upwards [ha,hc 2 le_rfl] with i hi hi'
    refine abs_le.mp ((hi' _ (m.continuous_sample r a _ i) hi.1).trans ?_)
    exact mul_le_mul_of_nonneg_left (Probe.high_uniform (by decide) (hi.2 _ le_rfl))
      (by positivity)
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (W.map f) (le_principal_iff.mpr hh)
  exact ⟨t,ht⟩

/-- The growth exponent of the reader is the endpoint of the radial band. -/
theorem reading (hl : Power m.u m.β l γ)
    (hr : ∀ᶠ i in atTop, Reader (m.β i) (2*m.u i) (l i))
    (hg : 0 ≤ γ) (hγ : γ ≤ 95/32) (hW : (W : Filter ℕ) ≤ atTop) :
    ∃ y ∈ Band (magneticExtension r.K) Δ γ, m.Represents r l W y := by
  obtain ⟨d,hd',_,he⟩ := band_gap hd.geometry.conformal hd.geometry.bounded
    (show γ < 3 by linarith only [hγ]) (hd.finite 3)
  choose L hL using m.values r hd hl hW
  have htest {J : Type} [Fintype J] (a : J → Word) (c : J → ℝ)
      (hp : combine a c (vector (magneticExtension r.K) Δ) ∈
        (Band (magneticExtension r.K) Δ d)ᗮ) : ∑ i, c i * L (a i) = 0 := by
    have hv := tendsto_finsetSum Finset.univ fun j _ => (hL (a j)).const_mul (c j)
    exact tendsto_nhds_unique hv
      ((m.packet_vanish r hd hl (w := a) (x := fun j => m.round (a j)) hr hγ
        (hg.trans hd'.le) hd' (fun j => m.tracks_round _) hp).mono_left hW)
  have : FiniteDimensional ℝ (Band (magneticExtension r.K) Δ d) := hd.finite d
  rw [← he]
  have ha : ∀ X : Raw, lin (vector (magneticExtension r.K) Δ) X ∈
      (Band (magneticExtension r.K) Δ d)ᗮ → lin L X = 0 := by
    intro X hx
    rw [lin_combine] at hx ⊢
    exact htest _ _ hx
  obtain ⟨y,hy,hy'⟩ := Horizon.represent _ _ _ ha
  refine ⟨y,hy,fun a z hz => ?_⟩
  have hv := ((m.stable r hd hl hr hγ a hz (m.tracks_round a)).mono_left hW).add (hL a)
  rw [zero_add,hy'] at hv
  exact hv.congr fun i => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
