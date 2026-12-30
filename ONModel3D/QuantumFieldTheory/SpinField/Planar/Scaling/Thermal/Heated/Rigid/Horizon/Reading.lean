module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Transfer

/-! A reading with polynomial growth has a representation on the
magnetic energy band, common to all converging lattice positions
of each separated word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage prediction)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

open Stress.Fixed.Shell (mirror)

namespace Scale

variable (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    {ι : Type} [Fintype ι] {w : ι → Word} {c : ι → ℝ}
    {x : ∀ j, ℕ → Fin (w j).length → Site}

variable {q : ℕ} {l : ℕ → Observable → ℝ} {W : Ultrafilter ℕ}

theorem realized : Uniqueness.Realizes ν S p m.u Q :=
  ⟨m.mesh.1,m.pos,m.mesh.2⟩

include m in
theorem geometry : Geometry r.K Δ :=
  Dose.Leg.geometry m.base.free m.base.nonzero m.base.recovers m.realized r

def Represents (l : ℕ → Observable → ℝ) (W : Ultrafilter ℕ) (y : Magnetic r.K Δ) : Prop :=
  ∀ (a : Word) (z : ℕ → Fin a.length → Site), m.Tracks a z →
    Tendsto (fun i => l i (m.sample r a z i)) W
      (𝓝 ⟪y,vector (magneticExtension r.K) Δ a⟫_ℝ)

variable {m}

theorem Growth.values (hl : m.Growth q l) (hW : (W : Filter ℕ) ≤ atTop) (a : Word) :
    ∃ t, Tendsto (fun i => l i (m.sample r a (m.round a) i)) W (𝓝 t) := by
  obtain ⟨D,hD⟩ := hl.bounded (X := m.sample r a (m.round a))
    ⟨m.continuous_sample r _ _,m.sample_bounded r (m.tracks_round a)⟩
  let f i := l i (m.sample r a (m.round a) i)
  have hh : ∀ᶠ i in (W : Filter ℕ), f i ∈ Set.Icc (-D) D :=
    (hD.filter_mono hW).mono fun _ hi => abs_le.mp hi
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (W.map f) (le_principal_iff.mpr hh)
  exact ⟨t,ht⟩

theorem Growth.packet (hl : m.Growth q l) (hx : ∀ i, m.Tracks (w i) (x i))
    (hd : ∃ C : ℝ, ∀ h : ℝ, 2 ≤ h → h^((2:ℝ)*(6*q+1:ℕ)) * |reflect r.K w c h| ≤ C) :
    Tendsto (fun i => ∑ j, c j * l i (m.sample r (w j) (x j) i)) atTop (𝓝 0) := by
  have ht := hl.vanish (m.localized r (c := c) hx) (m.packet_decay r hx hd)
  refine ht.congr' ?_
  filter_upwards [hl.reader] with i hi
  exact hi.sum Finset.univ c (fun j => m.continuous_sample r _ (x j) i)

theorem Growth.stable (hl : m.Growth q l) (a : Word) {z : ℕ → Fin a.length → Site}
    (hz : m.Tracks a z) :
    Tendsto (fun i => l i (m.sample r a z i) - l i (m.sample r a (m.round a) i))
      atTop (𝓝 0) := by
  let w : Fin 2 → Word := fun _ => a
  let x : ∀ j, ℕ → Fin (w j).length → Site := ![z,m.round a]
  have hx : ∀ i, m.Tracks (w i) (x i) := by
    intro i
    fin_cases i
    · exact hz
    exact m.tracks_round a
  have hd : ∃ C : ℝ, ∀ h : ℝ, 2 ≤ h →
      h^((2:ℝ)*(6*q+1:ℕ)) * |reflect r.K w ![1,-1] h| ≤ C := by
    refine ⟨0,fun h _ => ?_⟩
    simp [reflect,w,Fin.sum_univ_two]
  simpa only [w,x,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    one_mul,neg_one_mul,← sub_eq_add_neg] using hl.packet r hx hd

theorem Growth.reading (hl : m.Growth q l) (hW : (W : Filter ℕ) ≤ atTop) :
    ∃ y ∈ Band (magneticExtension r.K) Δ ((2:ℝ)*(6*q+1:ℕ)), m.Represents r l W y := by
  let h := m.realized
  have hw := Bond.cluster_wick m.base.free hS m.base.nonzero h.cluster
  obtain ⟨_,_,hf⟩ := Dose.Sphere.count m.base.free m.base.nonzero m.base.recovers Current.bounded_twist
  choose L hL using hl.values r hW
  have htest {J : Type} [Fintype J] (a : J → Word) (c : J → ℝ)
      (hd : ∃ C : ℝ, ∀ h : ℝ, 2 ≤ h → h^((2:ℝ)*(6*q+1:ℕ)) * |reflect r.K a c h| ≤ C) :
      ∑ i, c i * L (a i) = 0 := by
    have ht := tendsto_finsetSum Finset.univ fun j _ => (hL (a j)).const_mul (c j)
    exact tendsto_nhds_unique ht
      ((hl.packet r (w := a) (x := fun j => m.round (a j))
        (fun j => m.tracks_round _) hd).mono_left hW)
  obtain ⟨y,hy,he⟩ := band r (m.geometry r) hw (d := (2:ℝ)*(6*q+1:ℕ)) (by positivity)
    (hf h r _).1 L (fun a c => htest a c)
  refine ⟨y,hy,fun a z hz => ?_⟩
  have ht := ((hl.stable r a hz).mono_left hW).add (hL a)
  rw [zero_add,he] at ht
  exact ht.congr fun i => sub_add_cancel _ _

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
