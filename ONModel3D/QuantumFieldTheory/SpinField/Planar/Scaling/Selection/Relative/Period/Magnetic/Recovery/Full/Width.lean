module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Track

/-! The private update and the physical initial legs fit into a common smaller cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed bits)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Letter.Packet.Field.Symmetry (Compatible)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
local notation "E" => (A → Mass F u)


theorem placing [Fintype κ] (p : Slot.Placement F u) :
    ∀ᶠ q in 𝓝 u, Slot.Placement F q := by
  have ht : ∀ᶠ q in 𝓝 u, ∀ i, Slot.ValidLocal F q (F.lowWord i) := by
    refine eventually_all.mpr fun i => ?_
    have he := eventually_all.mpr fun j => eventually_gt_nhds ((p.localWord i).2.2 j)
    exact he.mono fun _ hh => ⟨(p.localWord i).1,(p.localWord i).2.1,hh⟩
  exact ht.mono fun _ hh => ⟨p.lattice,hh⟩

theorem narrower [Fintype κ] (hb : 1 < S.clearance) (hu : 1/3 < u) {d : ℝ} (hd : d < u)
    (h : Room F u η γ) (p : Slot.Placement F u) :
    ∃ b > 1, ∃ q < u, d < q ∧ Report.Region S.grading u q S.r b ∧
      Room F q η γ ∧ Slot.Placement F q := by
  obtain ⟨b,h₁,h₂⟩ := exists_between hb
  have hs := mul_lt_mul_of_pos_right h₂ S.grading.positive
  have he := (add_lt_add_right hs S.r).trans_le S.region.edge
  have hr : ∀ᶠ q in 𝓝[<] u, 1/3 < q ∧ S.r + b*S.grading.fraction < q ∧
      Slot.Placement F q :=
    ((eventually_gt_nhds hu).and ((eventually_gt_nhds he).and (placing p))).filter_mono nhdsWithin_le_nhds
  obtain ⟨q,hq,hq₀,h₀,h₃,hp⟩ := ((show ∀ᶠ q in 𝓝[<] u, q < u from self_mem_nhdsWithin).and
    (((eventually_gt_nhds hd).filter_mono nhdsWithin_le_nhds).and hr)).exists
  have hqu : q < u := hq
  exact ⟨b,h₁,q,hqu,hq₀,⟨S.region.nonneg,S.region.small,by linarith only [h.upper,h₁],
    by linarith only [S.region.side,hs],h₃.le⟩,
    ⟨h.fit,hqu.trans h.upper,h₀.le,h.width,h.radius,h.small⟩,hp⟩

theorem initial_normalized [Nonempty A] (h : Room F u η γ) (p : Slot.Placement F u)
    (ρ : Group3 →* Equiv.Perm A) (z Δ : ℝ) :
    normalized (bits ρ) η (Local.Start.initial h p z Δ) :=
  ⟨Local.Start.total z _ _,Local.Start.project h p ρ z Δ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
