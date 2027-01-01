module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Price

/-! Restrict marked packets to one connected output containing y.
The price accounts for every mark before this restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}


abbrev Marked := Σ D : Finset (Finset Site), Mark D

def fiber (m : ℕ) (H : ℝ) (y : Site) (n : ℕ) : Finset Marked :=
  (admissible m H y n).sigma fun D =>
    univ.filter fun a : Mark D => Cluster m H a ∧ y ∈ output m a

theorem mem_fiber {p : Marked} : p ∈ fiber m H y n ↔
    Cluster m H p.2 ∧ y ∈ output m p.2 ∧ size p.1 = n := by
  constructor
  · intro h
    obtain ⟨hd,ha⟩ := mem_sigma.mp h
    exact ⟨(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2,(mem_admissible.mp hd).2⟩
  rintro ⟨hc,hy,hn⟩
  exact mem_sigma.mpr ⟨mem_admissible.mpr ⟨⟨p.2,hc,hy⟩,hn⟩,
    mem_filter.mpr ⟨mem_univ _,hc,hy⟩⟩

theorem fiber_price (m : ℕ) (H : ℝ) (y : Site) (n : ℕ) :
    ∑ p ∈ fiber m H y n, price p.1 ≤ Register.constant m H ^ n := by
  rw [fiber,sum_sigma]
  refine le_trans (b := ∑ _ ∈ admissible m H y n, (1:ℝ)) ?_ ?_
  · refine sum_le_sum fun D hD => ?_
    obtain ⟨a,ha,_⟩ := (mem_admissible.mp hD).1
    exact price_subsum ha.1 _
  simpa using admissible_card m H y n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
