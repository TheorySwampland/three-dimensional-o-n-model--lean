module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Linear
import Mathlib.Tactic.Abel

/-! A small field can be changed by a constant and a bounded sum of
unit differences. Projecting a representative of a symmetric field
preserves its estimates and makes it admissible for the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Finset Filter Reference
open Meet.Reading (Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays canon summed_scale summed_sum)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average average_apply average_carry
  average_input zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update (Layers Invariant)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hh : Homogeneous p} {β : Group3 →* Equiv.Perm A}
    {m k n : ℕ} {K : Channel (width m) A} {b d D E B : ℝ} {H G : Layers A}
    {X Y Z : Hilbert p}

def Rep (hh : Homogeneous p) (k : ℕ) (d D b B : ℝ) (X : Hilbert p) : Prop :=
  ∃ H : Layers A, Decays p (2*k) d D H ∧ Shifts hh (2*k) b B (X - summed p H)

namespace Rep

theorem mono {d' b' B' : ℝ} (h : Rep hh k d D b B X)
    (hn : n ≤ k) (hd : d' ≤ d) (hD : D ≤ E)
    (hb : b' ≤ b) (hB : B ≤ B') : Rep hh n d' E b' B' X := by
  obtain ⟨H,hH,he⟩ := h
  exact ⟨H,hH.mono (by omega) hd hD,he.mono (by omega) hb hB⟩

theorem scale (h : Rep hh k d D b B X) (c : ℝ) : Rep hh k d (|c| * D) b (|c| * B) (c • X) := by
  obtain ⟨H,hH,he⟩ := h
  refine ⟨c • H,hH.scale c,?_⟩
  rw [summed_scale,← smul_sub]
  exact shift_scale he c

theorem sub (h : Rep hh k d D b B X) (hk : 1 ≤ k) (hd : 0 < d)
    (g : Decays p (2*k) d E G) : Rep hh k d (D+E) b B (X-summed p G) := by
  obtain ⟨H,hH,he⟩ := h
  have hg : Decays p (2*k) d E (-G) := by
    simpa only [abs_neg,abs_one,one_mul,neg_one_smul] using g.scale (-1)
  have hz : summed p (-G) = -summed p G := by
    simpa only [neg_one_smul] using summed_scale (p := p) G (-1)
  refine ⟨H+(-G),sum_layers (by omega) hH hg,?_⟩
  rw [summed_add hk hd hH hg,hz]
  rwa [show X - summed p G - (summed p H + -summed p G) = X - summed p H by abel]

theorem project (h : Rep hh k d D b B X)
    (hs : Symmetric β p) (hK : Respects β K) (hp : ∀ S x, 0 < entries p S x)
    (hk : 1 ≤ k) (hd : 0 < d) (hb : 0 < b)
    (hx : hs.projection hK X = X) :
    ∃ H : Layers A, Decays p (2*k) d D H ∧ Invariant β H ∧
      Shifts hh (2*k) b B (X - summed p H) := by
  obtain ⟨H,hH,he⟩ := h
  have hu := hs.project_shifts hK hp hk hb he
  rw [map_sub,hx,hs.project_summed hK hp hk hd hH] at hu
  exact ⟨_,hs.average_decays hp (by omega) hH,average_carry β H,hu⟩

theorem admissible (h : Rep hh k d D b B X)
    (hs : Symmetric β p) (hK : Respects β K) (hp : ∀ S x, 0 < entries p S x)
    (hk : 1 ≤ k) (hd : 0 < d) (hb : 0 < b)
    (hx : hs.projection hK X = X) :
    ∃ H : Layers A, Admissible β p (2*k) d (D+D) H ∧
      Shifts hh (2*k) b B (X - summed p H) := by
  obtain ⟨H,hH,hi,he⟩ := h.project hs hK hp hk hd hb hx
  have ha := Chain.Scale.Report.Gain.Carrier.Tier.center_input hh hk hd hH hi
  refine ⟨_,ha.1,?_⟩
  obtain ⟨c,hc⟩ := Chain.Scale.Report.Gain.Carrier.Tier.zeroMean_sum hd hk hH
  have hc' := Chain.Scale.Report.Gain.Carrier.Tier.constant_shifts (d := b) hh
    (show 1 ≤ 2*k by omega) c
  rw [← hc] at hc'
  have h₀ := Shifts.add hb hk he hc'
  rw [add_zero,sub_add_sub_cancel] at h₀
  exact h₀

end Rep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
