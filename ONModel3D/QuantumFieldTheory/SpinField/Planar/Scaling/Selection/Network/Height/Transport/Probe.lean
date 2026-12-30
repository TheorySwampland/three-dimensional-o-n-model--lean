module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A family of tested physical systems on integer grids gives
the hidden estimate for a single reciprocal radius. That same
radius satisfies the intermediate wall bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical NonGaussian Filter MeasureTheory
open Equator.Rigid (axialUnit Growth Measured)
open Planar.Recovery.Plane (Realization exists_realization)
open Planar.Recovery.Strong.Mesh (field)
open Eliminate (sampleMesh)
open Eliminate.Origin (Middle)
open Letter.Packet.Field.Radial (System)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Thermal.Exclusion.Detection.Mixing (factor)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Equator.Loop.Time.Light.Plane (nested_le)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {M A q Δ : ℝ} {m n : ℕ}

/-- The separation and the shell price are fixed before choosing
the integer sequence. The system on the sequence can be chosen freely. -/
def Supplies (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (Q : FieldLaw 2) (M : ℝ) (m : ℕ) : Prop :=
  ∀ {N : ℕ → ℕ} (hr : Uniqueness.Realizes ν S p N Q) {a : ℕ → Spacing}
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (he : ∀ i, (a i).val = (Real.exp (Real.log (N i)))⁻¹),
    ∃ (ρ : Measure Planar.Recovery.Block.Coupling.Space) (_ : IsProbabilityMeasure ρ)
      (π : ℕ → Planar.Recovery.Block.Coupling.Space → SpinConfiguration 2)
      (G : Planar.Recovery.Block.Coupling.Space → Field 2)
      (c : Realization ρ ν.toMeasure Q π G (fun i => field S (probeUnit ν S p) (a i)))
      (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ))
      (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (d : Surface c hν hS ha hl hn hu hW (log_top hr) he),
      Tested c hν hS ha hl hn hu hW (log_top hr) he d N M m

/-- A common exterior bound with thermal tests on the very same grid. -/
def Available (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (Q : FieldLaw 2) (A : ℝ) (m : ℕ) : Prop :=
  ∀ {N : ℕ → ℕ} (hr : Uniqueness.Realizes ν S p N Q) {a : ℕ → Spacing}
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (he : ∀ i, (a i).val = (Real.exp (Real.log (N i)))⁻¹),
    ∃ (ρ : Measure Planar.Recovery.Block.Coupling.Space) (_ : IsProbabilityMeasure ρ)
      (π : ℕ → Planar.Recovery.Block.Coupling.Space → SpinConfiguration 2)
      (G : Planar.Recovery.Block.Coupling.Space → Field 2)
      (c : Realization ρ ν.toMeasure Q π G (fun i => field S (probeUnit ν S p) (a i)))
      (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ))
      (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (d : Surface c hν hS ha hl hn hu hW (log_top hr) he),
      Equipped c hν hS ha hl hn hu hW (log_top hr) he d N A m

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}

theorem Available.near (hs : Available hν hS p Q A m) (hp : p ≠ 0)
    (hheat : Uniqueness.ThermalInput ν S p hS)
    (hg : CommonGap Q q) (hq : 0 ≤ q)
    (hn : 0 < n) (hmb : factor m * (reciprocal n hn).val ≤ 2)
    {r : ℕ → ℕ} (hr : StrictMono r) (h₀ : ∀ i, 0 < r i) :
    NearAlong hν hS p Q (reciprocal n hn) (2/(reciprocal n hn).val) q A r := by
  intro _ hl X Z hz hx k u hfar hk ha hl' hn'
  let R := reciprocal n hn
  let N := fun i => n*r i
  have hN : Uniqueness.Realizes ν S p N Q := sample_realizes hn hr h₀ hν hS hp hl
  have hQ := hN.cluster
  have hd := (cluster_competes hν hS hp hQ).1
  have he := sample_time hn h₀
  obtain ⟨ρ,hρ,π,G,c,U,W,hU,hW,d,ht⟩ := hs hN ha hl hd he
  obtain ⟨_,hgr⟩ := Growth.of_twist hν Current.bounded_twist
  have hpos := hgr.unit hν hS hp hQ
  have c' := normalize c hν hS hp ha hl hpos
  refine ⟨ρ,hρ,π,(fun ξ => gain Q • G ξ),c',U,W,_,hU,hW,log_top hN,he,?_⟩
  intro v y hy hv
  have hr' : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 R.val) :=
    (sample_scale hn hr h₀).mono_left hU
  have hk' : Tendsto (fun i => (k i:ℝ)/N i) U (𝓝 (u*R.val)) := by
    refine ((hk.mono_left hU).mul hr').congr fun i => ?_
    have hri : (r i:ℝ) ≠ 0 := (Nat.cast_pos.mpr (h₀ i)).ne'
    rw [← mul_div_assoc,div_mul_cancel₀ _ hri]
  obtain ⟨z,hz'⟩ := estimate_of_system c hν hS ha hl hd hU hW (log_top hN) he d (log_ratio hN)
    hp ht hheat hg hq R.property hmb hr' X hz hx hfar hk' v y hy hv
  obtain ⟨z',hz''⟩ := range c hν c' hS hpos ha hl hd hl' hn' hU (nested_le U hW) (log_top hN) he
    (Set.mem_range_self z)
  exact ⟨z',by rw [hz'']; exact hz'⟩

theorem eliminate_of_system (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hheat : Uniqueness.ThermalInput ν S p hS)
    (hs : ∃ A ≥ (0:ℝ), ∀ᶠ m in atTop, Available hν hS p Q A m) :
    ∃ R : Spacing, R.val < 1/4096 ∧ ∃ C ≥ (0:ℝ), Middle ν S p Q R C ∧
      ∃ D ≥ (0:ℝ), ∃ q > (3:ℝ), Hidden hν S p Q R (2/R.val) q D := by
  obtain ⟨q,hq,hg⟩ := above hν hS hp hw hQ
  obtain ⟨A,hA,h⟩ := hs
  obtain ⟨m,hs'⟩ := h.exists
  obtain ⟨n,hn,hR,hmb,C,hC,hmid⟩ := length hν hS hp hw hQ m
  refine ⟨_,hR,C,hC,hmid,A+1,add_nonneg hA zero_le_one,q,hq,?_⟩
  exact Near.hidden_of_strict
    (fun _ hr h₀ => hs'.near hp hheat hg (by linarith only [hq]) hn hmb hr h₀)
    hp hQ s hR

theorem Supplies.available (hs : Supplies hν hS p Q M m)
    (hm : 4 ≤ m) (h : Uniform M A m) : Available hν hS p Q A m := by
  intro N hr a ha hl hn he
  obtain ⟨ρ,hρ,π,G,c,U,W,hu,hW,d,ht⟩ := hs hr ha hl hn he
  exact ⟨ρ,hρ,π,G,c,U,W,hu,hW,d,equip c hν hS ha hl hn hu hW (log_top hr) he d
    (log_ratio hr) hm h ht⟩

theorem Supplies.near (hs : Supplies hν hS p Q M m) (hp : p ≠ 0)
    (hheat : Uniqueness.ThermalInput ν S p hS)
    (hg : CommonGap Q q) (hq : 0 ≤ q) (hm : 4 ≤ m) (h : Uniform M A m)
    (hn : 0 < n) (hmb : factor m * (reciprocal n hn).val ≤ 2)
    {r : ℕ → ℕ} (hr : StrictMono r) (h₀ : ∀ i, 0 < r i) :
    NearAlong hν hS p Q (reciprocal n hn) (2/(reciprocal n hn).val) q A r := by
  exact Available.near (hs.available hm h) hp hheat hg hq hn hmb hr h₀

theorem eliminate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hheat : Uniqueness.ThermalInput ν S p hS)
    (hs : ∃ M ≥ (0:ℝ), ∀ᶠ m in atTop, Supplies hν hS p Q M m) :
    ∃ R : Spacing, R.val < 1/4096 ∧ ∃ C ≥ (0:ℝ), Middle ν S p Q R C ∧
      ∃ D ≥ (0:ℝ), ∃ q > (3:ℝ), Hidden hν S p Q R (2/R.val) q D := by
  obtain ⟨M,hM,h⟩ := hs
  obtain ⟨A,hA,h'⟩ := uniform Current.bounded_twist hM
  refine eliminate_of_system hν hS hp hw hQ s hheat ⟨A,hA.le,?_⟩
  filter_upwards [eventually_ge_atTop 4,h,h'] with m hm hs' hu using hs'.available hm hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
