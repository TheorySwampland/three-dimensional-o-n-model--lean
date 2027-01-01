module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On all sufficiently deep observations the two optical derivatives satisfy
the same exponential decay with a fixed loss in the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open Equator.Quiet.Profile.Transport
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Equator.Quiet.Profile.Insertion (Pricing Rate)
open Source.Expansion (counter counter_nonneg)
open Peak (Sample)
variable {s : Scene hν hS hp} {r : Rates} {δ δ₀ C₀ m ε B C A K U D X : ℝ}
    {n : ℕ} {z : Sample}

theorem Base.fixed (h : Base s) : Fixed s := by
  intro B hB
  have hb : 1 ≤ enlarged B := by unfold enlarged; linarith only [hB]
  obtain ⟨δ,hδ,δ₀,hd,C₀,_,hg⟩ := h (enlarged B) (zero_lt_one.trans_le hb)
  obtain ⟨P⟩ := Equator.Quiet.Profile.Insertion.pricing hν (zero_le_one.trans hb)
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate hν
  obtain ⟨C,hc⟩ := graph hν hb
  refine ⟨δ,hδ,δ₀,hd,max 20 C₀,le_max_of_le_left (by norm_num),fun r hr => ?_⟩
  have hw := width hδ hd hr
  have hr' : s.Room r δ₀ C₀ :=
    ⟨hr.exponent,hr.width,hr.outer,hr.inner,hr.field,hr.sensor,hr.annulus,
      (le_max_right ..).trans hr.factor⟩
  obtain ⟨K,hK,N₁,η₁,hη₁,hh⟩ := hg r hr'
  obtain ⟨n,hn,hn'⟩ := optical_order hw.epsilon.1
  obtain ⟨A,ha⟩ := uniform hν (n+1)
  obtain ⟨L,hL,hl⟩ := recovery hn hc.cost hK
  obtain ⟨U,_,η₂,hη₂,N₂,hu⟩ := calibration s r
  obtain ⟨η₃,hη₃,N₃,hs⟩ := s.slice r hw.first.1 hr.width
  obtain ⟨η₄,hη₄,N₄,hm⟩ := duration s (margin s hw B A C U n P T)
  refine ⟨L,hL,max (max N₁ N₂) (max N₃ N₄),min (min η₁ η₂) (min η₃ η₄),
    lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄),?_⟩
  intro z hz ht hv
  simp only [max_le_iff] at ht
  simp only [le_min_iff] at hv
  have hm' := hm z hz ht.2.2 hv.2.2
  have he := hm'.stage hw hz hn' ha hc (hs z hz ht.2.1 hv.2.1)
    (hu z hz ht.1.2 hv.1.2 hm'.depth)
  exact he.transfer hK hl (hh z hz ht.1.1 hv.1.1)

theorem actual (s : Scene hν hS hp) (h : Base s) : Fixed s := h.fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
