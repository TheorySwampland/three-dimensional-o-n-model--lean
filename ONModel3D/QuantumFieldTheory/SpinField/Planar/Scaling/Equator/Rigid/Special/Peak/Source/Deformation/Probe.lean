module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Placed
import Mathlib.Tactic.Linarith

/-! The two masks are indistinguishable by a fixed separating
wall as the aperture closes. This includes the physical bare
spin and does not depend on a rate for the other endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing PositiveSource cut)
open Equator.Quiet.Profile.Price (Hole Paid)
open Stress.Fixed Critical
open Decay (Shape Mask probe)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {X : ℕ → Observable} {r B K Q : ℝ} {G : Frame} {p : Site} {q : Hole} {a : Mask}
    {f : Point 2 → ℝ} {Y : Observable} {k : Mixed.Symbol}

theorem probe_quote {P : Pricing ν B} (hp : Prepared P G (8*r))
    (hf : PositiveSource f B) (ha : Shape r a) (hK : 0 < K)
    (hc : ∀ y, |a y - cut r y| ≤ K*r)
    (hz : q.x = p) (hx : q.X = Mixed.slot G.ν G.t Y k) (h : G.Fits q (r/8))
    (hq : q.charge ≤ Q/(r/128)^3) :
    Paid (G.region p (8*r)) (G.site f) (probe G Y k p a f - shield G Y k p r f)
      (price P.A P.C K Q r) := by
  have he := hp.state
  subst ν p
  have hr : G.Ready P (8*r) := ⟨hp.time,hp.smooth,hp.fine,hp.room,hp.small⟩
  have ht := estimate h hr hf ha (Decay.round ha.pos) hK hc hq
  rw [Hole.value,hx] at ht
  exact ht

def Changes (a : ℝ → Mask) : Prop :=
  ∃ K > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), Shape r (a r) ∧ ∀ x, |a r x - cut r x| ≤ K*r

theorem changes {d : ℝ} {g : ℕ → Point 2 → ℝ} {A : ℝ → Mask}
    (h : Setup u F ν X) (hu : Fine u F) (P : Pricing ν B)
    (he : ∀ᶠ i in u, PositiveSource (g i) B) (hd : 0 < d)
    (p : ℕ → Site) (k : Mixed.Symbol) (ha : Changes A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Local u F g p d (fun i =>
      probe (F i) (X i) k (p i) (A r) (g i) - shield (F i) (X i) k (p i) r (g i)) ε := by
  obtain ⟨Q,_,hq⟩ := placed h p
  obtain ⟨K,hK,hk⟩ := ha
  have ht := price_zero P.A P.C K Q
  filter_upwards [ht.eventually_le_const hε,hk,Ioo_mem_nhdsGT
    (by linarith only [hd] : 0 < d/8),Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/64)]
    with r hr hᵣ hd' hs
  have hm : r ∈ Ioc (0:ℝ) 1 := ⟨hd'.1,by linarith only [hs.2]⟩
  have h₀ := h.prepare hu P (by linarith only [hd'.1] : 0 < 8*r) (by linarith only [hs.2])
  filter_upwards [h₀,he,hq _ hm k] with i hi hi' hq'
  obtain ⟨q,hp,hx,hf,hq''⟩ := hq'
  have hb := probe_quote hi hi' hᵣ.1 hK hᵣ.2 hp hx hf hq''
  exact (hb.extend ((F i).region_mono _ (by linarith only [hd'.2] : 8*r ≤ d))).mono hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
