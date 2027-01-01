module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Average

/-! Track the central magnetic readout uniformly at either endpoint of a step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


def reference (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hR : 0 < R) (s : ℝ) :=
  codim ν t * Grid.raw hν t hR s

def Tracking (hν : IsFreeBoundaryState betaChi ν) (C : ℝ) (k N : ℕ) :=
  ∀ {F : Frame}, F.ν = ν → ∀ {w : Window} {t R d : ℝ}, Setup F w t R d →
    ∀ {h : ℝ}, 0 < h → h ≤ d/2 → N ≤ Equator.Quiet.Profile.width (F.t+t) →
    ∀ {s E : ℝ}, Optics.Range E s → ∀ hR : 0 < R,
      |H F w h t s - reference hν (F.t+t) hR s| ≤ C * E^k * d

theorem tracking (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C ≥ (1:ℝ), ∃ k N : ℕ, Tracking hν C k N := by
  obtain ⟨B,hb⟩ := Optics.constants hν
  obtain ⟨C,hC,hu⟩ := Grid.comparison hν
  obtain ⟨U,hU,N,hh⟩ := Grid.bounded hν
  obtain ⟨k,hk⟩ := total_price hb.price.1 hC.le hU.le
  refine ⟨max 1 (total B C U 1),le_max_left ..,k,N,?_⟩
  intro F hF w t R d p h hp hd hn s E g hR
  subst ν
  have he := p.average hb g hp hd hu (hh _ hn hR s)
  exact he.trans (mul_le_mul_of_nonneg_right ((hk E g.one).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans g.one) _)))
    p.small.1.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
