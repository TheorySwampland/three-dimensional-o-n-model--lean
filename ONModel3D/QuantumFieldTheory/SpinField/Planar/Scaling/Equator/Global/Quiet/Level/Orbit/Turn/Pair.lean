module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Enlarge
import UniqueCFT.Conformal.WordVacuum

/-! Price an increment in its original frame. The two local
models can be different because the interval being enlarged
remains the same global patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Set Real Metric Biarc Loop.Time Pivot
open Strong.Hinge (arc Paid)
open Strong.Opening (frameCharge)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {p q q' : Patch} {Y : Set Space} {F J K : Set ℂ} {f k o : Frame}
    {a b d s w l g C u t e c : ℝ}

local notation "𝓜" => planeNet G.net

def pricePair (l g d u C c : ℝ) :=
  (fare l g d u C + fare l g d u C) + ENNReal.ofReal c + (fare l g d u C + fare l g d u C)

theorem pair [TopologicalSpace.SeparableSpace H]
    (h : Relay f k a b s)
    (h₁ : Turn.Station p q f Y a d s w) (h₂ : Turn.Station p q' k Y b d s w)
    (src : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hC : 0 ≤ C) (hu : Pivot.Uniform (ξ T) 𝓜 C)
    (ht : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s) (hpaid : Paid (ξ T) 𝓜 (s/2) (4*g) 0 u)
    (hy : IsOpen Y) (hf : IsOpen F) (hj : IsOpen J) (hk : IsOpen K)
    (hs : Seam 𝓜 (frontier F)) (hs' : Seam 𝓜 (frontier J))
    (hs'' : Seam 𝓜 (frontier (stereo ⁻¹' Y)))
    (hi : f.disk a ⊆ F) (hi' : K ⊆ k.disk b)
    (hw : stereo ⁻¹' Y ⊆ F) (hw' : F ⊆ J) (hw'' : J ⊆ K)
    (ha : Disjoint (stereo ⁻¹' p.below) (stereo ⁻¹' Y))
    (hb : Bornology.IsBounded J) (hn : ((stereo ⁻¹' p.above) ∩ K).Nonempty)
    (hpush : Push (stereo ⁻¹' p.below) J ((stereo ⁻¹' p.above) ∩ K))
    (he : Approximable (𝓜 J).commutant)
    (ha' : arc o 0 ∩ J ⊆ stereo ⁻¹' p.below)
    (ho : -(3/4:ℝ) ≤ o.base 0) (hL : o.disk t ⊆ J)
    (hx : ∀ z ∈ ((stereo ⁻¹' p.below) ∩ J) ∪ (stereo ⁻¹' Y), z ∉ arc o 0 →
      z ∈ o.disk (t/1000000) ∧ -e ≤ o.score 0 (stereo z))
    (hp : Paid (ξ T) 𝓜 t e 0 c) :
    frameCharge (ξ T) 𝓜 (stereo ⁻¹' p.below) F (stereo ⁻¹' Y) ≤ pricePair l g d u C c := by
  have m : Seamless 𝓜 := ⟨src.planar,src.circles⟩
  have hD := p.below_open.preimage stereo_continuous
  have hY := hy.preimage stereo_continuous
  have hx' := src.planar.spatial_test (src.circles 1 one_pos) hc hY (hb.subset (hw.trans hw'))
  have hfirst := relay h (fun _ => h₁.direct m hr v hC hu ht hd hg hg' hpaid)
    (fun _ => h₂.direct m hr v hC hu ht hd hg hg' hpaid)
    src v hr hl hc p.below_open hy hi (hw''.trans hi')
  rw [unmask hD ha F,unmask hD ha J] at hfirst
  have hlast := relay h.opposed_frames (fun _ => h₁.inverse m hr v hC hu ht hd hg hg' hpaid)
    (fun _ => h₂.inverse m hr v hC hu ht hd hg hg' hpaid)
    src v hr hl hc p.above_open hy hi hi'
  refine (two_frames src v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum src.unit) hx'
    hD (p.above_open.preimage stereo_continuous) hf hj hk hY hs hs' hs'' hw hw' hw''
    ha (p.disjoint.preimage _) hb hn hpush).trans (add_le_add (add_le_add hfirst ?_) hlast)
  exact price_raised m v he hD hj hY (o.score_rim m hr _ _) hs' hb ha' (hw.trans hw')
    ha ho hL hx hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
