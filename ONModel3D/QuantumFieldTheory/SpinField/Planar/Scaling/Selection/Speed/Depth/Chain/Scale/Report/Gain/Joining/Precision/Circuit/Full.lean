module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Run

/-! A complete child block suffices at the true finite boundary. Larger packets need no completion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Parent (Entries Length)
open Turn
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z K₁ T : ℝ}
    {η : Wide} {m a : ℕ} (g : Scheme F u r H δ m a) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A) (x : Bundle.Pair F u r)
    (M : Finset Site) (P : Site → Word A m → Law A) {S S' : Finset (Finset Site)}

open Precision.Count (Connected)
open Acceleration.Support (Space)
open Filter
open scoped Topology

variable {ι : Type} {f : Filter ι} {G ε : ℝ} (cap : Experiment.Capacity hc J ε G)
    {N : ℕ} {Y : Finset Site} {M₀ : ℕ → Finset Site} {E : ℕ → Finset (Finset Site)}

variable (q : ℝ) (base : Source A F (r*(1/2+δ)) r H)
    (xs : ℕ → Bundle.Pair F u r)
    (v : ℕ → Entries A F (r*(1/2+δ)) r)

open Draw (choices mem_choices)
open Cluster (child child_output child_mem)
open Letter.Period.Magnetic.Packing (Grid)

def Full (m : ℕ) (Y : Finset Site) (S : Finset (Finset Site)) : Prop :=
  ∀ z, Y = {z} → ∀ i : Grid m, child z i ⊆ S

include g in
theorem full_fiber {z : Site} (hf : Full m {z} S) :
    (choices m H S {z}).filter (fun e => Register.size e.1 = 1) = Draw.fiber m H z 1 := by
  ext e
  rw [mem_filter,mem_choices,Draw.mem_fiber]
  constructor
  · rintro ⟨⟨_,hp,he⟩,hs⟩
    exact ⟨hp,he.symm ▸ mem_singleton_self z,hs⟩
  rintro ⟨hp,he,hs⟩
  have ht : Register.output m e.1 = {z} := by
    have hu := Draw.lone (m := m) hp.1 hs e.2
    rw [hu] at he
    have hm := hp.1.output_card g.nonneg g.large
    have hn := Cluster.size_lower hp.1
    have hc := card_pos.mpr (show (Register.output m e.1).Nonempty from ⟨z,he⟩)
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (Register.output m e.1).card = 1 by omega)
    rw [hi] at he
    rw [hi,mem_singleton.mp he]
  have hc : Register.Cluster m H e.1 := original_cluster hp hs
  obtain ⟨i,hi⟩ := Cluster.child_of_mem (Register.mem_fiber.mpr
    ⟨hc,ht.symm ▸ mem_singleton_self z,hs⟩)
  exact ⟨⟨hi ▸ hf z rfl i,hp,(Draw.lone (m := m) hp.1 hs e.2).trans ht⟩,hs⟩

theorem full_sum {z : Site} (hf : Full m {z} S) :
    ∑ e ∈ choices m H S {z}, Draw.price e.1 • single g η x q {z} e.1 =
      ∑ i : Grid m, Raise.part g η q x (Register.mem_fiber.mp (child_mem g z i)).1
        (child_output z i) := by
  have he (S : Finset (Finset Site)) (h : Full m {z} S) :
      ∑ e ∈ choices m H S {z}, Draw.price e.1 • single g η x q {z} e.1 =
      ∑ e ∈ Draw.fiber m H z 1, Draw.price e.1 • single g η x q {z} e.1 := by
    rw [← full_fiber g h]
    exact (sum_subset (filter_subset _ _) (fun e h₁ h₂ => by
      have hs : Register.size e.1 ≠ 1 := fun hs => h₂ (mem_filter.mpr ⟨h₁,hs⟩)
      rw [single,dite_eq_right (fun h => hs h.2.2),smul_zero])).symm
  have hh := covers m g.nonneg {z}
  refine (he S hf).trans ((he _ ?_).symm.trans (single_sum g η x q hh))
  rintro z' he' i
  obtain rfl := singleton_injective he'
  have hc := (Register.mem_fiber.mp (child_mem g z i)).1
  obtain ⟨w⟩ := Draw.possible hc.1
  have ho := Draw.lone (m := m) hc.1 (Register.mem_fiber.mp (child_mem g z i)).2.2 w
  exact hh ⟨child z i,w⟩ ⟨hc.1,ho.symm ▸ hc.2⟩ (ho.trans (child_output z i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
